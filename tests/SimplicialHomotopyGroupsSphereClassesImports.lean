module

import HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses

/-! Import test for the classes of pointed spheres in simplicial homotopy groups. -/

open HigherToposTheory

example : List Lean.Name := [
  ``SimplicialHomotopyGroup.exists_sphereClass_eq,
  ``SimplicialHomotopyGroup.sphereClassLift_sphereClass,
  ``SimplicialHomotopyGroup.map_injective_of_trivialKanFibrations]
