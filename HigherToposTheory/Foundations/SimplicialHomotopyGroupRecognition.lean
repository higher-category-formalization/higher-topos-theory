module

public import HigherToposTheory.Chapter1.SimplicialMappingPathComparison
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Foundations.SimplicialHomotopyGroups
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import all HigherToposTheory.Chapter1.RightMappingCompositionChoices
import HigherToposTheory.Chapter1.CubicalBoundaryLifting
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter5.SpacesCotensorPoints
import HigherToposTheory.Foundations.SimplicialHomotopyExactSequence
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsEquivalences
import LeanFormalizations.Quasicategories.CylinderMappingFiber
import LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion

/-! # Kan boundary lifting from simplicial homotopy invariants -/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.SimplicialMappingPath

/-- Surjectivity on components gives an actual lift of each vertex through the
mapping-path target, by Kan path lifting. -/
theorem boundaryZero_target_of_surjective_mapπ₀ {A B : SSet.{u}} [A.KanComplex] [B.KanComplex]
    (f : A ⟶ B) (h₀ : Function.Surjective (mapπ₀ f)) :
    HasLiftingProperty (SSet.boundary 0).ι (target f) := by
  let := mappingPath_target_fibration f
  apply hasLiftingProperty_boundaryZero_of_nonempty_fibers
  intro g
  obtain ⟨c, hc⟩ := h₀ (π₀.mk (SSet.yonedaEquiv g))
  obtain ⟨v, hv⟩ := exists_vertex_of_mapπ₀_eq (target f) (mapπ₀ (inclusion f) c) (by
    rw [← mapπ₀_comp_apply, inclusion_target, hc])
  have hw : SSet.yonedaEquiv.symm v ≫ target f = g := by
    apply SSet.yonedaEquiv.injective
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact ⟨SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm v) (𝟙 _) (by simpa using hw))⟩

end HigherToposTheory.SimplicialMappingPath

namespace HigherToposTheory.SimplicialHomotopyGroup

private def componentClass {X : SSet.{u}} (x : X _⦋0⦌) : π₀ X → SimplicialHomotopyGroup X 0 x :=
  let simplex (y : X _⦋0⦌) : X.PtSimplex 0 x := ⟨SSet.const y, boundary.hom_ext₀⟩
  π₀.lift (fun y ↦ mk (simplex y)) (fun y z e ↦ by
    obtain ⟨r⟩ := (nonempty_relStruct₀_iff (simplex z) (simplex y)).2
      ⟨SSet.yonedaEquiv.symm e.edge, fun j ↦ by
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · simpa only [ite_eq_left (show (0 : Fin 2) = 0 from rfl), ite_true, simplex,
            SSet.yonedaEquiv_symm_zero] using e.δ_zero_yonedaEquiv_symm
        · obtain rfl := Subsingleton.elim i (0 : Fin 1)
          simpa only [show (0 : Fin 1).succ = 1 from rfl, show (1 : Fin 2) ≠ 0 by decide,
            ite_false, simplex,
            SSet.yonedaEquiv_symm_zero] using e.δ_one_yonedaEquiv_symm⟩
    exact (mk_eq_mk_of_relStruct r).symm)

private theorem map_fiber_zero_eq_one {E B : SSet.{u}} {p : E ⟶ B}
    (h₀ : Function.Injective (mapπ₀ p)) {b : B _⦋0⦌} {e : E _⦋0⦌} (he : p.app _ e = b)
    (a : SimplicialHomotopyGroup (fiber p b : SSet.{u}) 0 (fiberPt he)) :
    map (fiber p b).ι e (fiber_ι_app_fiberPt he) a = 1 := by
  induction a using SimplicialHomotopyGroup.induction_on with
  | h α =>
    let y := (fiber p b).ι.app (op ⦋0⦌) (SSet.yonedaEquiv α.map)
    have hy : p.app (op ⦋0⦌) y = b := by
      change ((fiber p b).ι ≫ p).app _ (SSet.yonedaEquiv α.map) = b
      rw [fiber_ι_comp]
      simp
    have hc : π₀.mk y = π₀.mk e := h₀ (by simp only [mapπ₀_mk, hy, he])
    have hα : α.pushforward' (fiber p b).ι e (fiber_ι_app_fiberPt he) =
        (⟨SSet.const y, boundary.hom_ext₀⟩ : E.PtSimplex 0 e) := by
      ext : 1
      change α.map ≫ (fiber p b).ι = SSet.const ((fiber p b).ι.app _ (SSet.yonedaEquiv α.map))
      rw [← SSet.yonedaEquiv_symm_zero, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
    rw [map_mk, hα]
    exact congrArg (componentClass e) hc

private theorem subsingleton_fiber_group {E B : SSet.{u}} [B.KanComplex] {p : E ⟶ B}
    [Fibration p] (h₀ : Function.Injective (mapπ₀ p))
    (hπ : ∀ (e : E _⦋0⦌) (n : ℕ),
      Function.Bijective (map (n := n + 1) (x := e) p _ rfl))
    {b : B _⦋0⦌} {e : E _⦋0⦌} (he : p.app _ e = b) (n : ℕ) :
    Subsingleton (SimplicialHomotopyGroup (fiber p b : SSet.{u}) n (fiberPt he)) := by
  refine ⟨fun a a' ↦ ?_⟩
  suffices ∀ c : SimplicialHomotopyGroup (fiber p b : SSet.{u}) n (fiberPt he), c = 1 from
    (this a).trans (this a').symm
  intro c
  have h : map (fiber p b).ι e (fiber_ι_app_fiberPt he) c = 1 := by
    cases n with
    | zero => exact map_fiber_zero_eq_one h₀ he c
    | succ m =>
      subst b
      apply (hπ e m).injective
      rw [map_one, ← map_comp]
      exact map_eq_one_of_eq_const _ fiber_ι_comp _ _
  obtain ⟨d, rfl⟩ := (map_fiber_ι_eq_one_iff he c).1 h
  exact (boundaryMap_eq_one_iff he d).2 (by
    subst b
    exact (hπ e n).surjective d)

private theorem rlp_terminal_of_subsingleton_groups {K : SSet.{u}} [K.KanComplex]
    (x : K _⦋0⦌) (hπ : ∀ (y : K _⦋0⦌) (n : ℕ), Subsingleton (SimplicialHomotopyGroup K n y)) :
    (monomorphisms SSet.{u}).rlp (terminal.from K) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a g} _ ↦ ?_⟩
  cases n with
  | zero =>
    have hi : IsInitial (∂Δ[0] : SSet.{u}) := by
      rw [boundary_zero]
      exact Subcomplex.isInitialBot
    exact CommSq.HasLift.mk' ⟨SSet.const x, hi.hom_ext _ _, terminalIsTerminal.hom_ext _ _⟩
  | succ n =>
    let y := a.app (op ⦋0⦌) (boundaryLastVertex n)
    let F : (g : (∂Δ[n + 1] : SSet.{u}) ⟶ K) →
        g.app (op ⦋0⦌) (boundaryLastVertex n) = y → _ := fun g _ ↦ simplicialMapClass g
    let L := sphereClassLift (X := K) (n := n) (x := y) F (fun g g' _ _ H h₀ h₁ _ ↦
      (simplicialMapClass_eq_iff_homotopy g g').2 ⟨simplicialHomotopyOfCylinder H h₀ h₁⟩)
    have h : sphereClass a (x := y) rfl = sphereClass (SSet.const y) (by simp) :=
      (hπ y n).elim _ _
    have hc : simplicialMapClass a = simplicialMapClass (SSet.const y) := by
      simpa only [L, sphereClassLift_sphereClass, F] using congrArg L h
    obtain ⟨l, hl⟩ := (exists_simplex_extension_iff_simplicialMapClass_eq_const a).2 ⟨y, hc⟩
    exact CommSq.HasLift.mk' ⟨l, hl, terminalIsTerminal.hom_ext _ _⟩

/-- A Kan fibration over a Kan complex lifts every boundary if it is bijective on components and
on positive homotopy groups at every source vertex. The degree `n + 1` boundary is detected in
degree `n` of the strict vertex fiber. -/
theorem rlp_monomorphisms_of_bijective_homotopyGroups {E B : SSet.{u}} [B.KanComplex]
    (p : E ⟶ B) [Fibration p] (h₀ : Function.Bijective (mapπ₀ p))
    (hπ : ∀ (e : E _⦋0⦌) (n : ℕ),
      Function.Bijective (map (n := n + 1) (x := e) p _ rfl)) :
    (monomorphisms SSet.{u}).rlp p := by
  have hp : rightFibrations p := by
    rintro _ _ _ @⟨n, i, _⟩
    infer_instance
  apply rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers p hp
  intro g
  let b := SSet.yonedaEquiv g
  have hg : g = SSet.const b := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  obtain ⟨c, hc⟩ := h₀.surjective (π₀.mk b)
  obtain ⟨v, hv⟩ := exists_vertex_of_mapπ₀_eq p c hc
  have hf : (monomorphisms SSet.{u}).rlp (terminal.from (fiber p b : SSet.{u})) := by
    refine rlp_terminal_of_subsingleton_groups (fiberPt hv) (fun y n ↦ ?_)
    have hy : p.app (op ⦋0⦌) ((fiber p b).ι.app (op ⦋0⦌) y) = b := by
      change ((fiber p b).ι ≫ p).app _ y = b
      rw [fiber_ι_comp]
      simp
    have hfy : fiberPt hy = y := Subtype.ext rfl
    simpa only [hfy] using subsingleton_fiber_group h₀.injective hπ hy n
  let i := liftFiber p b (pullback.fst p g) (by rw [pullback.condition, hg, SSet.comp_const])
  let j : (fiber p b : SSet.{u}) ⟶ pullback p g :=
    pullback.lift (fiber p b).ι (stdSimplex.isTerminalObj₀.from _) (by
      rw [fiber_ι_comp, hg, SSet.comp_const])
  let e : pullback p g ≅ (fiber p b : SSet.{u}) :=
    ⟨i, j, by
      apply pullback.hom_ext
      · simp [i, j]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _,
      (cancel_mono (fiber p b).ι).1 (by simp [i, j])⟩
  let : IsIso e.hom := e.isIso_hom
  rw [← show e.hom ≫ terminal.from _ = terminal.from (pullback p g) from
    terminalIsTerminal.hom_ext _ _]
  exact ((monomorphisms SSet.{u}).rlp).comp_mem e.hom _ (rlp_of_isIso _ e.hom) hf

end HigherToposTheory.SimplicialHomotopyGroup

namespace HigherToposTheory

open SimplicialMappingPath SimplicialHomotopyGroup MonoidalCategory MonoidalClosed

/-- A map of Kan complexes is a geometric weak equivalence if it is bijective on components and
on every positive simplicial homotopy group at every source vertex. -/
theorem simplicialGeometricWeakEquivalences_of_bijective_homotopyGroups
    {A B : SSet.{u}} [A.KanComplex] [B.KanComplex] (f : A ⟶ B)
    (h₀ : Function.Bijective (mapπ₀ f))
    (hπ : ∀ (x : A _⦋0⦌) (n : ℕ), Function.Bijective (map (n := n + 1) (x := x) f _ rfl)) :
    simplicialGeometricWeakEquivalences f := by
  have hs := mappingPath_source_rlp f
  let : Fibration (source f) := (SSet.modelCategoryQuillen.fibration_iff _).2
    fun _ _ i hi ↦ hs i (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi)
  let : Fibration (target f) := mappingPath_target_fibration f
  let : (obj f).KanComplex := kanComplex_of_fibration (target f)
  have hsrc := (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 hs
  have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hinc : simplicialGeometricWeakEquivalences (inclusion f) := by
    apply simplicialGeometricWeakEquivalences.of_postcomp _ (source f) hsrc
    rw [inclusion_source]
    exact simplicialGeometricWeakEquivalences.of_isIso _
  have hinc₀ := bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory (inclusion f)
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hinc)
  have ht₀ : Function.Bijective (mapπ₀ (target f)) := by
    apply (Function.Bijective.of_comp_iff _ hinc₀).1
    have hc : mapπ₀ (target f) ∘ mapπ₀ (inclusion f) = mapπ₀ f := by
      funext c
      change mapπ₀ (target f) (mapπ₀ (inclusion f) c) = _
      rw [← mapπ₀_comp_apply, inclusion_target]
    rwa [hc]
  let H : SSet.Homotopy (source f ≫ f) (target f) :=
    simplicialHomotopyOfCylinder ((β_ (obj f) (Δ[1] : SSet.{u})).hom ≫ uncurry (path f))
      (by rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint, ← curry_arrowEndpoint,
        curry_uncurry, path_initial])
      (by rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint, ← curry_arrowEndpoint,
        curry_uncurry, target])
  have htπ (z : (obj f) _⦋0⦌) (n : ℕ) :
      Function.Bijective (map (n := n + 1) (x := z) (target f) _ rfl) := by
    apply (map_bijective_iff_of_homotopy (x := z) H _ _ rfl rfl).1
    have hsrcTrivial : trivialKanFibrations (source f) :=
      trivialKanFibrations_eq_rlp_monomorphisms ▸ hs
    have hc : map (n := n + 1) (x := z) (source f ≫ f) _ rfl =
        map f _ rfl ∘ map (source f) ((source f).app _ z) rfl :=
      funext (map_comp _ _ rfl _ _ rfl)
    rw [hc]
    exact (hπ ((source f).app _ z) n).comp
      (map_bijective_of_trivialKanFibrations hsrcTrivial _ rfl)
  have ht := rlp_monomorphisms_of_bijective_homotopyGroups (target f) ht₀ htπ
  rw [← inclusion_target f]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hinc
    ((rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 ht)

end HigherToposTheory
