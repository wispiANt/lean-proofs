"""Repository checks beyond Palomar's mechanical metadata minimum."""
import re


def normalize(name):
    return " ".join(name.split()).casefold()


def check_people(data):
    """Model credits belong in automation and review. Preserve source bylines."""
    models = set()
    for method in data["automation"]["methods"]:
        names = method.get("models", [])
        if isinstance(names, str):
            names = [names]
        if not isinstance(names, list) or not all(isinstance(name, str) for name in names):
            raise ValueError("automation.methods[].models must contain model names")
        models.update(normalize(name) for name in names)
    project = data["project"]
    maintainers = project.get("responsible_maintainers")
    if maintainers is None:
        maintainers = project.get("responsible_maintainer")
        if not isinstance(maintainers, list):
            maintainers = [maintainers]
    for field, people in (("authors", project["authors"]),
                          ("responsible_maintainers", maintainers)):
        for person in people:
            name = normalize(person["name"] if isinstance(person, dict) else person)
            if name in models or re.match(r"ai\s*:|gpt-\d|claude (opus|sonnet|haiku)\b", name):
                raise ValueError(f"project.{field} contains a model credit: {name!r}. "
                                 "Identify the responsible people and credit AI in automation.")


def axiom_errors(status, observed):
    """Check the union for advertised results, independently of the allowed ceiling."""
    # AxiomProbe.lean emits JSON null for names absent from the environment.
    missing = [name for name, entry in observed.items() if entry is None]
    if missing:
        return [f"{name}: not declared in the solution module or its imports" for name in missing]

    def compare(where, declared, names):
        if not isinstance(declared, list) or not all(isinstance(x, str) for x in declared):
            return [f"{where} must be a list of axiom names"]
        actual = {axiom for name in names for axiom in observed[name]["axioms"]}
        if actual != set(declared):
            return [f"{where} declares {declared}, Lean reports {sorted(actual)}"]
        return []

    errors = compare("status.axioms", status.get("axioms"), observed)
    for index, result in enumerate(status.get("main_results", [])):
        if "axioms" in result:
            names = result["declaration"]
            if isinstance(names, str):
                names = [names]
            errors.extend(compare(f"status.main_results[{index}].axioms", result["axioms"], names))
    return errors
