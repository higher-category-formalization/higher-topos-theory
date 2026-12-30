module

public import HigherToposTheory.Chapter5.SpacesCotensorPoints
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses
public import LeanFormalizations.Quasicategories.FilteredUniverse
import all HigherToposTheory.Chapter5.SpacesCotensorPoints
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses

/-!
# Homotopy groups in a larger universe

Let `X` be a simplicial set in the universe `u`, `x` a vertex, and `U X` its lift to the universe
`u + 1`. We compare the simplicial homotopy groups of `X` and of `U X`.

- `SimplicialHomotopyGroup.uliftMap`: the map `πₙ(X, x) ⟶ πₙ(U X, x)`. For a Kan complex and `n > 0`
  it is a bijective homomorphism (`uliftMap_mul`, `bijective_uliftMap`).
- `SimplicialHomotopyGroup.uliftSphere`: the lift of a map `∂Δ[n + 1] ⟶ X`. Every element of
  `πₙ(X, x)` is the class of a pointed sphere, and `uliftMap` sends it to the class of the lifted
  sphere (`exists_sphereClass_uliftMap`).
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev U := SSet.uliftFunctor.{u + 1, u}

namespace SimplicialHomotopyGroup

variable {X : SSet.{u}} {n : ℕ} {x : X _⦋0⦌}

/-- The point of the lifted simplicial set. -/
abbrev uliftPoint (x : X _⦋0⦌) : ((SSet.uliftFunctor.{u + 1, u}).obj X) _⦋0⦌ := ULift.up x

/-- A simplex in the larger universe. -/
private def liftSimplex (p : (Δ[n] : SSet.{u}) ⟶ X) : (Δ[n] : SSet.{u + 1}) ⟶ U.obj X :=
  SSet.yonedaEquiv.symm (ULift.up (SSet.yonedaEquiv p))

@[reassoc]
private theorem δ_liftSimplex (p : (Δ[n + 1] : SSet.{u}) ⟶ X) (i : Fin (n + 2)) :
    stdSimplex.δ i ≫ liftSimplex p = liftSimplex (stdSimplex.δ i ≫ p) := by
  refine (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
  exact congrArg ULift.up (stdSimplex.yonedaEquiv_δ_comp p i).symm

private theorem liftSimplex_const :
    liftSimplex (SSet.const x : (Δ[n] : SSet.{u}) ⟶ X) = SSet.const (ULift.up x) := by
  apply SSet.yonedaEquiv.injective
  exact (Equiv.apply_symm_apply _ _).trans rfl

/-- A pointed simplex in the larger universe. -/
private def liftPt (p : X.PtSimplex n x) : (U.obj X).PtSimplex n (ULift.up x) where
  map := liftSimplex p.map
  comm := by
    obtain _ | n := n
    · ext
    · refine boundary.hom_ext fun i ↦ ?_
      rw [boundary.ι_ι_assoc, δ_liftSimplex, PtSimplex.δ_map, liftSimplex_const]
      rfl

private def liftMulStruct {p q r : X.PtSimplex n x} {i : Fin n}
    (s : PtSimplex.MulStruct p q r i) :
    PtSimplex.MulStruct (liftPt p) (liftPt q) (liftPt r) i where
  map := liftSimplex s.map
  δ_castSucc_castSucc_map := by rw [δ_liftSimplex, s.δ_castSucc_castSucc_map]; rfl
  δ_succ_castSucc_map := by rw [δ_liftSimplex, s.δ_succ_castSucc_map]; rfl
  δ_succ_succ_map := by rw [δ_liftSimplex, s.δ_succ_succ_map]; rfl
  δ_map_of_lt j hj := by rw [δ_liftSimplex, s.δ_map_of_lt j hj, liftSimplex_const]
  δ_map_of_gt j hj := by rw [δ_liftSimplex, s.δ_map_of_gt j hj, liftSimplex_const]

private def liftRelStruct {p q : X.PtSimplex n x} {i : Fin (n + 1)}
    (s : PtSimplex.RelStruct p q i) : PtSimplex.RelStruct (liftPt p) (liftPt q) i where
  map := liftSimplex s.map
  δ_castSucc_map := by rw [δ_liftSimplex, s.δ_castSucc_map]; rfl
  δ_succ_map := by rw [δ_liftSimplex, s.δ_succ_map]; rfl
  δ_map_of_lt j hj := by rw [δ_liftSimplex, s.δ_map_of_lt j hj, liftSimplex_const]
  δ_map_of_gt j hj := by rw [δ_liftSimplex, s.δ_map_of_gt j hj, liftSimplex_const]

variable (X n x) in
/-- The comparison of the homotopy groups of a simplicial set in two universes. -/
def uliftMap : SimplicialHomotopyGroup X n x →
    SimplicialHomotopyGroup ((SSet.uliftFunctor.{u + 1, u}).obj X) n (uliftPoint x) :=
  Quot.lift (fun p ↦ mk (liftPt p)) fun _ _ ⟨r⟩ ↦ mk_eq_mk_of_relStruct (liftRelStruct r)

/-- The comparison of the homotopy groups in two universes is multiplicative. -/
theorem uliftMap_mul [X.KanComplex] (a b : SimplicialHomotopyGroup X (n + 1) x) :
    uliftMap X (n + 1) x (a * b) = uliftMap X (n + 1) x a * uliftMap X (n + 1) x b := by
  induction a using induction_on with | h p => ?_
  induction b using induction_on with | h q => ?_
  rw [mk_mul_mk]
  exact (mk_mul_mk_of_mulStruct (liftMulStruct (mulStruct p q _))).symm

private theorem liftSimplex_injective {p q : (Δ[n] : SSet.{u}) ⟶ X}
    (h : liftSimplex p = liftSimplex q) : p = q :=
  SSet.yonedaEquiv.injective (ULift.up_injective (SSet.yonedaEquiv.symm.injective h))

private theorem exists_liftSimplex_eq (p : (Δ[n] : SSet.{u + 1}) ⟶ U.obj X) :
    ∃ q, liftSimplex q = p :=
  ⟨SSet.yonedaEquiv.symm (SSet.yonedaEquiv p).down, by
    rw [liftSimplex, Equiv.apply_symm_apply]
    exact Equiv.symm_apply_apply _ _⟩

variable (X n x) in
/-- The comparison of the homotopy groups in two universes is bijective. -/
theorem bijective_uliftMap [X.KanComplex] : Function.Bijective (uliftMap X (n + 1) x) := by
  constructor
  · intro a b h
    induction a using induction_on with | h p => ?_
    induction b using induction_on with | h q => ?_
    obtain ⟨r⟩ := (nonempty_relStruct_last_iff _ _).2 ((mk_eq_mk_iff _ _).1 (h :
      mk (liftPt p) = mk (liftPt q)))
    obtain ⟨m, hm⟩ := exists_liftSimplex_eq r.map
    refine mk_eq_mk_of_relStruct
      { map := m
        δ_castSucc_map := ?_, δ_succ_map := ?_, δ_map_of_lt := fun j hj ↦ ?_
        δ_map_of_gt := fun j hj ↦ ?_ }
    all_goals apply liftSimplex_injective; rw [← δ_liftSimplex, hm]
    · exact r.δ_castSucc_map
    · exact r.δ_succ_map
    · exact (r.δ_map_of_lt j hj).trans liftSimplex_const.symm
    · exact (r.δ_map_of_gt j hj).trans liftSimplex_const.symm
  · intro a
    induction a using induction_on with | h p => ?_
    obtain ⟨m, hm⟩ := exists_liftSimplex_eq p.map
    refine ⟨mk { map := m, comm := ?_ }, congrArg mk (RelativeMorphism.ext hm)⟩
    refine boundary.hom_ext fun i ↦ ?_
    rw [boundary.ι_ι_assoc]
    apply liftSimplex_injective
    rw [← δ_liftSimplex, hm, PtSimplex.δ_map]
    exact liftSimplex_const.symm

/-- A pointed sphere in the larger universe. -/
def uliftSphere (g : (∂Δ[n + 1] : SSet.{u}) ⟶ X) :
    (∂Δ[n + 1] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj X :=
  (boundaryULiftIso.{u} (n + 1)).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map g

/-- The lift of spheres is natural. -/
theorem uliftSphere_comp {Y : SSet.{u}} (g : (∂Δ[n + 1] : SSet.{u}) ⟶ X) (f : X ⟶ Y) :
    uliftSphere (g ≫ f) = uliftSphere g ≫ (SSet.uliftFunctor.{u + 1, u}).map f := by
  rw [uliftSphere, uliftSphere, Functor.map_comp, Category.assoc]

/-- Every sphere of the lifted simplicial set is the lift of a sphere. -/
theorem exists_uliftSphere_eq
    (h : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj X) :
    ∃ g, uliftSphere g = h := by
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u + 1}
  refine ⟨ff.preimage ((boundaryULiftIso.{u} (n + 1)).hom ≫ h), ?_⟩
  rw [uliftSphere, ff.map_preimage, Iso.inv_hom_id_assoc]

/-- The lift of a pointed sphere is pointed. -/
theorem uliftSphere_app (g : (∂Δ[n + 1] : SSet.{u}) ⟶ X)
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex n) = x) :
    (uliftSphere g).app (op ⦋0⦌) (boundaryLastVertex n) = uliftPoint x := by
  subst hg
  rfl

private theorem ι_uliftSphere (g : (∂Δ[n + 1] : SSet.{u}) ⟶ X) (j : Fin (n + 2)) :
    boundary.ι j ≫ uliftSphere g = liftSimplex (boundary.ι j ≫ g) := by
  apply SSet.yonedaEquiv.injective
  exact Eq.trans rfl (Equiv.apply_symm_apply _ _).symm

/-- Every class of the homotopy group is represented by a pointed sphere, whose lift represents the
lifted class. -/
theorem exists_sphereClass_uliftMap [X.KanComplex] (a : SimplicialHomotopyGroup X n x) :
    ∃ (g : (∂Δ[n + 1] : SSet.{u}) ⟶ X) (hg : g.app (op ⦋0⦌) (boundaryLastVertex n) = x),
      sphereClass g hg = a ∧
        uliftMap X n x a = sphereClass (uliftSphere g) (uliftSphere_app g hg) := by
  induction a using induction_on with | h p => ?_
  obtain ⟨v, hv, hv'⟩ := exists_pointedSphereMap p
  obtain ⟨g, hg, h⟩ : ∃ (g : (∂Δ[n + 1] : SSet.{u}) ⟶ X)
      (_ : g.app (op ⦋0⦌) (boundaryLastVertex n) = x), g = pointedSphereMap v := by
    exact ⟨_, pointedSphereMap_app v, rfl⟩
  subst h
  refine ⟨_, hg, sphereClass_eq_mk _ hv hv', (sphereClass_eq_mk _ ?_ fun j ↦ ?_).symm⟩
  · rw [ι_uliftSphere, hv]
    rfl
  · rw [ι_uliftSphere, hv', liftSimplex_const]

end SimplicialHomotopyGroup

end

end HigherToposTheory
