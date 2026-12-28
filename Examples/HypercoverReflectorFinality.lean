module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter6.NToposRemarks
import HigherToposTheory.Chapter7.HypercompletionExistence
import HigherToposTheory.Chapter7.HypercoverReflectorFinality
import Examples.SplitHypercoverResolution
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Reflecting the original two-open augmentation

On the open-set site of `Bool`, a split refinement of the two-open cover has no map back
from the terminal representable. The test follows its original augmentation through the
pointwise completion and through the chosen left adjoints. On the discrete three-point site,
we also pass to the slice over the proper two-point open and reflect an augmentation without
a strict section there. Its restriction to a singleton has a vertex, and the comparison
over the singleton preserves both the original projection and the augmentation at that vertex.
-/

open CategoryTheory Limits Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HypercoverReflectorFinalityExample

open HypercoverFiniteRefinement HypercoverFiniteRefinementExample SplitHypercoverResolutionExample
open LocalModelStructure StrictLocalLifting
open SSet.HomotopyCategory (homMk)

local notation "J" => Opens.grothendieckTopology Bool
local notation "Shv" => SSet.Subcomplex.toSSet (SiteSheaves.sheavesOnSite (nerveTopology J))
local notation "Hyp" => SSet.Subcomplex.toSSet (hypercompletion Shv)

private theorem twoOpenCompletedAugmentation :
    ∃ (W : (Opens Bool)ᵒᵖ ⥤ SSet.{0}) (p : W ⟶ G)
      (a : presheaves (nerve (Opens Bool)) ⟶ Shv) (L : Shv ⟶ Hyp),
      IsSplitHypercover J p ∧ IsEmpty (G ⟶ W) ∧
      IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι ∧
      IsQuasicategoryLeftAdjoint L (hypercompletion Shv).ι ∧
      IsIso (homMk ((completedHypercoverAugmentation p).map (a ≫ L))) ∧
      IsFinal Hyp ((a ≫ L).app (op ⦋0⦌) (completedHypercoverPresheaf W)) := by
  obtain ⟨a, ha, _⟩ := exists_topologicalLocalization_sheavesOnSite (nerveTopology J)
  let : (Shv : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, hL⟩ := (isInfinityTopos_sheavesOnSite
    (nerveTopology J)).exists_accessibleLeftExactLocalization_hypercompletion
  obtain ⟨W, p, _, lift, hp, _, _, _⟩ := refinement_exists
  let hX : IsTerminal (⊤ : Opens Bool) := isTerminalTop
  exact ⟨W, p, a, L, hp, ⟨refinement_no_global_section lift⟩, ha.adjunction, hL.adjunction,
    isIso_completedHypercoverAugmentation J hX hp.1 ha.adjunction hL.adjunction ha.leftExact hL.leftExact,
    isFinal_completedHypercoverPresheaf J hX hp.1 ha.adjunction hL.adjunction ha.leftExact hL.leftExact⟩

private abbrev Interval := (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})

private noncomputable def projectedInterval {D : SSet.{1}} {x y : D _⦋0⦌} (e : D.Edge x y) :
    Interval.op ⟶ D.op :=
  opFunctor.map ((uliftStdIso.{0, 1} ⦋1⦌).hom ≫ SSet.yonedaEquiv.symm e.edge)

private theorem projectedInterval_vertex {D : SSet.{1}} {x y : D _⦋0⦌} (e : D.Edge x y)
    (v : Interval.op _⦋0⦌) :
    (projectedInterval e).app (op ⦋0⦌) v = opObjEquiv.symm x ∨
      (projectedInterval e).app (op ⦋0⦌) v = opObjEquiv.symm y := by
  let t := SSet.yonedaEquiv.symm e.edge
  let u := (uliftStdIso.{0, 1} ⦋1⦌).hom.app (op ⦋0⦌) (opObjEquiv v)
  change opObjEquiv.symm (t.app (op ⦋0⦌) u) = opObjEquiv.symm x ∨
    opObjEquiv.symm (t.app (op ⦋0⦌) u) = opObjEquiv.symm y
  have hy : SSet.yonedaEquiv t = e.edge := Equiv.apply_symm_apply _ _
  obtain ⟨n, hn⟩ := stdSimplex.obj₀Equiv.symm.surjective u
  fin_cases n
  · left
    apply congrArg opObjEquiv.symm
    rw [← hn]
    change edgeSource t = x
    exact (edge_δ_one t).symm.trans ((congrArg (D.δ 1) hy).trans e.src_eq)
  · right
    apply congrArg opObjEquiv.symm
    rw [← hn]
    change edgeTarget t = y
    exact (edge_δ_zero t).symm.trans ((congrArg (D.δ 0) hy).trans e.tgt_eq)

private theorem twoOpenProjection :
    ∃ (W : (Opens Bool)ᵒᵖ ⥤ SSet.{0}) (p : W ⟶ G)
      (a : presheaves (nerve (Opens Bool)) ⟶ Shv) (L : Shv ⟶ Hyp),
      IsSplitHypercover J p ∧ IsEmpty (G ⟶ W) ∧
      ∀ v, IsInitial (Hyp).op
        ((projectedInterval (completedHypercoverAugmentation p) ≫ opFunctor.map (a ≫ L)).app
          (op ⦋0⦌) v) := by
  obtain ⟨a, ha, _⟩ := exists_topologicalLocalization_sheavesOnSite (nerveTopology J)
  let : (Shv : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, hL⟩ := (isInfinityTopos_sheavesOnSite
    (nerveTopology J)).exists_accessibleLeftExactLocalization_hypercompletion
  obtain ⟨W, p, _, lift, hp, _, _, _⟩ := refinement_exists
  refine ⟨W, p, a, L, hp, ⟨refinement_no_global_section lift⟩, ?_⟩
  apply projectedHypercoversAreFinal J (show IsTerminal (⊤ : Opens Bool) from isTerminalTop)
    (projectedInterval (completedHypercoverAugmentation p)) _ ha.adjunction hL.adjunction
    ha.leftExact hL.leftExact
  intro v
  rcases projectedInterval_vertex (completedHypercoverAugmentation p) v with hv | hv
  · exact ⟨W, p, hp.1, hv⟩
  · exact ⟨G, 𝟙 G, (Split.id_isSplitHypercover _ J).1, hv⟩

private def twoPoints : Opens (Fin 3) := ⟨{0, 1}, isOpen_discrete _⟩

private def singletonOpen (x : Fin 3) : Opens (Fin 3) := ⟨{x}, isOpen_discrete _⟩

private theorem twoPoints_not_terminal : ¬ Nonempty (IsTerminal twoPoints) := by
  rintro ⟨h⟩
  have h₂ := (h.from (⊤ : Opens (Fin 3))).le (Set.mem_univ (2 : Fin 3))
  simp [twoPoints] at h₂

private def twoPointSieve : Sieve twoPoints where
  arrows V _ := V ≤ singletonOpen 0 ∨ V ≤ singletonOpen 1
  downward_closed := fun h g ↦ h.imp g.le.trans g.le.trans

local notation "J₃" => Opens.grothendieckTopology (Fin 3)

private theorem twoPointSieve_strictLocalAcyclic :
    StrictLocalAcyclic J₃ (sieveSimplicialInclusion twoPointSieve) := by
  intro n
  rw [locallyLift_iff_exists]
  intro T a b _
  let t : T ⟶ twoPoints :=
    b.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
  refine ⟨twoPointSieve.pullback t, ?_, ?_⟩
  · rw [Opens.mem_grothendieckTopology]
    intro x hx
    have hx' : x = 0 ∨ x = 1 := by
      simpa [twoPoints] using t.le hx
    have hle : singletonOpen x ≤ T := by
      intro y hy
      have : y = x := hy
      simpa only [this] using hx
    refine ⟨singletonOpen x, homOfLE hle, ?_, rfl⟩
    change singletonOpen x ≤ singletonOpen 0 ∨ singletonOpen x ≤ singletonOpen 1
    rcases hx' with rfl | rfl
    · exact Or.inl le_rfl
    · exact Or.inr le_rfl
  · intro V g hg
    let : Subsingleton (twoPointSieve.functor.obj (op V)) :=
      inferInstanceAs (Subsingleton {f : V ⟶ twoPoints // twoPointSieve f})
    let : Subsingleton ((yoneda.obj twoPoints).obj (op V)) :=
      inferInstanceAs (Subsingleton (V ⟶ twoPoints))
    exact ⟨constMap (⟨g ≫ t, hg⟩ : twoPointSieve.functor.obj (op V)),
      hom_ext_const _ _, hom_ext_const _ _⟩

private theorem twoPointSieve_no_vertex {W : (Opens (Fin 3))ᵒᵖ ⥤ SSet.{0}}
    (r : W ⟶ (twoPointSieve.functor ⋙ Functor.const SimplexCategoryᵒᵖ))
    (z : (W.obj (op twoPoints)) _⦋0⦌) : False := by
  have h := ((r.app (op twoPoints)).app (op ⦋0⦌) z).property
  change twoPoints ≤ singletonOpen 0 ∨ twoPoints ≤ singletonOpen 1 at h
  rcases h with h | h
  · have h₁ := h (show (1 : Fin 3) ∈ twoPoints from by simp [twoPoints])
    simp [singletonOpen] at h₁
  · have h₀ := h (show (0 : Fin 3) ∈ twoPoints from by simp [twoPoints])
    simp [singletonOpen] at h₀

local notation "SliceJ" => GrothendieckTopology.over J₃ twoPoints
local notation "SliceShv" => SSet.Subcomplex.toSSet (SiteSheaves.sheavesOnSite (nerveTopology SliceJ))
local notation "SliceHyp" => SSet.Subcomplex.toSSet (hypercompletion SliceShv)

/-- Reflect the original moving augmentation on the literal slice over the two-point open. -/
private theorem properOpenSliceAugmentation :
    ¬ Nonempty (IsTerminal twoPoints) ∧
      ∃ (W : (Opens (Fin 3))ᵒᵖ ⥤ SSet.{0}) (p : W ⟶ representableSSet twoPoints)
        (a : presheaves (nerve (Over twoPoints)) ⟶ SliceShv) (L : SliceShv ⟶ SliceHyp),
        IsSplitHypercover J₃ p ∧
        IsEmpty (representableSSet (Over.mk (𝟙 twoPoints)) ⟶
          pullback (Functor.whiskerLeft (Over.forget twoPoints).op p)
            (representableSliceSection twoPoints)) ∧
        IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology SliceJ)).ι ∧
        IsQuasicategoryLeftAdjoint L (hypercompletion SliceShv).ι ∧
        IsIso (homMk ((completedHypercoverAugmentation (representableSliceAugmentation p)).map
          (a ≫ L))) := by
  obtain ⟨a, ha, _⟩ := exists_topologicalLocalization_sheavesOnSite (nerveTopology SliceJ)
  let : (SliceShv : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, hL⟩ := (isInfinityTopos_sheavesOnSite
    (nerveTopology SliceJ)).exists_accessibleLeftExactLocalization_hypercompletion
  obtain ⟨W, p, r, hp, _⟩ := SplitHypercoverResolution.hasSplitResolutions J₃ twoPoints
    _ _ twoPointSieve_strictLocalAcyclic
  have ⟨_, _, he⟩ := reflected_representableSliceAugmentation J₃ hp.1
    ha.adjunction hL.adjunction ha.leftExact hL.leftExact
  refine ⟨twoPoints_not_terminal, W, p, a, L, hp, ⟨?_⟩, ha.adjunction, hL.adjunction, he⟩
  intro s
  let T := Over.mk (𝟙 twoPoints)
  exact twoPointSieve_no_vertex r (((s ≫ pullback.fst _ _).app (op T)).app (op ⦋0⦌) (𝟙 T))

private def singletonIntoTwoPoints : singletonOpen 0 ⟶ twoPoints :=
  homOfLE (by
    change ({0} : Set (Fin 3)) ⊆ {0, 1}
    simp)

private abbrev singletonTerminal := Over.mk (𝟙 (singletonOpen 0))

private theorem singletonSlice_has_vertex {V : (Over (singletonOpen 0))ᵒᵖ ⥤ SSet.{0}}
    {q : V ⟶ representableSSet singletonTerminal}
    (hq : StrictLocalAcyclic (GrothendieckTopology.over J₃ (singletonOpen 0)) q) :
    Nonempty ((V.obj (op singletonTerminal)) _⦋0⦌) := by
  let T := singletonTerminal
  let hInitial : IsInitial ((boundary 0 : Subcomplex (Δ[0] : SSet.{0})) : SSet.{0}) :=
    Subcomplex.isInitialBot.ofIso (Subcomplex.eqToIso boundary_zero.symm)
  obtain ⟨S, hS, hl⟩ := (locallyLift_iff_exists _ _ q).1 (hq 0) T (hInitial.to _)
    (constMap (𝟙 T)) (hInitial.hom_ext _ _)
  rw [GrothendieckTopology.mem_over_iff, Opens.mem_grothendieckTopology] at hS
  obtain ⟨U, g, hg, hz⟩ := hS 0 (by simp [T, singletonTerminal, singletonOpen])
  have hle : singletonOpen 0 ≤ U := by
    change ({0} : Set (Fin 3)) ⊆ (U : Set (Fin 3))
    simpa using hz
  have hid : S (𝟙 T) := by
    have h := (Sieve.overEquiv T S).downward_closed hg (homOfLE hle)
    have he : homOfLE hle ≫ g = 𝟙 T.left := Subsingleton.elim _ _
    rw [he, Sieve.overEquiv_iff] at h
    exact (show Over.homMk (𝟙 T.left) = 𝟙 T from Over.mkIdTerminal.hom_ext _ _) ▸ h
  obtain ⟨lift, _, _⟩ := hl (𝟙 T) hid
  exact ⟨lift.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 _))⟩

/-- On the proper inclusion `{0} ⟶ {0,1}`, the original split hypercover acquires a vertex
after restriction. Both paths send the vertex to the same point of the original presheaf,
and the structural arrow read from the restricted augmentation is the given inclusion. -/
private theorem properOpenSliceAugmentationRestriction :
    ¬ IsIso singletonIntoTwoPoints ∧
    ∃ (W : (Opens (Fin 3))ᵒᵖ ⥤ SSet.{0}) (p : W ⟶ representableSSet twoPoints),
      IsSplitHypercover J₃ p ∧ IsEmpty ((W.obj (op twoPoints)) _⦋0⦌) ∧
      let f := singletonIntoTwoPoints
      let T := singletonTerminal
      let q := representableBaseChangeAugmentation f p
      let e := representableSliceRestrictionIso f p
      let fstX := pullback.fst (Functor.whiskerLeft (Over.forget twoPoints).op p)
        (representableSliceSection twoPoints)
      let fstY := pullback.fst (Functor.whiskerLeft (Over.forget (singletonOpen 0)).op q)
        (representableSliceSection (singletonOpen 0))
      ∃ z : ((pullback (Functor.whiskerLeft (Over.forget (singletonOpen 0)).op q)
          (representableSliceSection (singletonOpen 0))).obj (op T)) _⦋0⦌,
        let z' := (e.hom.app (op T)).app (op ⦋0⦌) z
        let T' := (Over.map f).obj T
        (fstX.app (op T')).app (op ⦋0⦌) z' =
          ((fstY ≫ Functor.whiskerLeft (Over.forget (singletonOpen 0)).op
            (pullback.fst p (Functor.whiskerRight (yoneda.map f)
              (Functor.const SimplexCategoryᵒᵖ)))).app (op T)).app (op ⦋0⦌) z ∧
        ((representableSliceAugmentation p).app (op T')).app (op ⦋0⦌) z' =
          ((representableSliceAugmentation q ≫ (representableSliceRestrictionTargetIso f).hom).app
            (op T)).app (op ⦋0⦌) z ∧
        ((representableSliceAugmentation p ≫ representableSliceSection twoPoints).app
          (op T')).app (op ⦋0⦌) z' = f := by
  refine ⟨?_, ?_⟩
  · intro h
    let := h
    have h₁ := (inv singletonIntoTwoPoints).le (show (1 : Fin 3) ∈ twoPoints by simp [twoPoints])
    simp [singletonOpen] at h₁
  obtain ⟨W, p, r, hp, _⟩ := SplitHypercoverResolution.hasSplitResolutions J₃ twoPoints
    _ _ twoPointSieve_strictLocalAcyclic
  let f := singletonIntoTwoPoints
  let T := singletonTerminal
  obtain ⟨z⟩ := singletonSlice_has_vertex (strictLocalAcyclic_representableSliceAugmentation J₃
    (strictLocalAcyclic_representableBaseChangeAugmentation J₃ f hp.1.1))
  refine ⟨W, p, hp, ⟨twoPointSieve_no_vertex r⟩, z, ?_, ?_, ?_⟩
  · exact congrArg (fun m ↦ (m.app (op T)).app (op ⦋0⦌) z)
      (representableSliceRestrictionIso_hom_fst f p)
  · exact congrArg (fun m ↦ (m.app (op T)).app (op ⦋0⦌) z)
      (representableSliceRestrictionIso_hom_snd f p)
  · exact (representableSliceSection_app ((Over.map f).obj T) _ _).trans (Category.id_comp f)

/-- The original augmentation refines the identity hypercover. At a vertex over the proper
open, both routes through the refinement give the same input to the augmented stage map. -/
private theorem properOpenSliceRefinementReadback :
    ∃ (W : (Opens (Fin 3))ᵒᵖ ⥤ SSet.{0}) (p : W ⟶ representableSSet twoPoints),
      IsSplitHypercover J₃ p ∧ IsEmpty ((W.obj (op twoPoints)) _⦋0⦌) ∧
      let f := singletonIntoTwoPoints
      let T := singletonTerminal
      let q := 𝟙 (representableSSet twoPoints)
      let h : p ≫ q = p := Category.comp_id p
      let r := representableBaseChangeAugmentationMap f p h
      let left := representableSliceAugmentationMap r (representableBaseChangeAugmentationMap_snd f p h) ≫
        (representableSliceRestrictionIso f q).hom
      let right := (representableSliceRestrictionIso f p).hom ≫
        Functor.whiskerLeft (Over.map f).op (representableSliceAugmentationMap p h)
      ∃ z : ((pullback (Functor.whiskerLeft (Over.forget (singletonOpen 0)).op
          (representableBaseChangeAugmentation f p))
          (representableSliceSection (singletonOpen 0))).obj (op T)) _⦋0⦌,
        (left.app (op T)).app (op ⦋0⦌) z = (right.app (op T)).app (op ⦋0⦌) z ∧
        ((representableSliceAugmentation q ≫ representableSliceSection twoPoints).app
          (op ((Over.map f).obj T))).app (op ⦋0⦌) ((right.app (op T)).app (op ⦋0⦌) z) = f := by
  obtain ⟨_, W, p, hp, hW, z, _, _, _⟩ := properOpenSliceAugmentationRestriction
  let f := singletonIntoTwoPoints
  let T := singletonTerminal
  refine ⟨W, p, hp, hW, z, ?_, ?_⟩
  · exact congrArg (fun m ↦ (m.app (op T)).app (op ⦋0⦌) z)
      (representableSliceRestrictionIso_naturality f p (Category.comp_id p))
  · exact (representableSliceSection_app ((Over.map f).obj T) _ _).trans (Category.id_comp f)

private def emptyIntoSingleton : (⊥ : Opens (Fin 3)) ⟶ singletonOpen 0 := homOfLE bot_le

/-- Restrict the moving vertex further along the proper empty open into the singleton. The
direct and successive restrictions agree there, and their augmentation reads the composite. -/
private theorem properOpenSliceSuccessiveRestrictionReadback :
    ¬ IsIso emptyIntoSingleton ∧
    ∃ (W : (Opens (Fin 3))ᵒᵖ ⥤ SSet.{0}) (p : W ⟶ representableSSet twoPoints),
      IsSplitHypercover J₃ p ∧ IsEmpty ((W.obj (op twoPoints)) _⦋0⦌) ∧
      let f := singletonIntoTwoPoints
      let g := emptyIntoSingleton
      let T := Over.mk (𝟙 (⊥ : Opens (Fin 3)))
      let q := representableBaseChangeAugmentation f p
      let qg := representableBaseChangeAugmentation g q
      let R := pullback (Functor.whiskerLeft (Over.forget twoPoints).op p)
        (representableSliceSection twoPoints)
      let left := representableSliceAugmentationMap (representableBaseChangeAugmentationCompIso g f p).hom
          (representableBaseChangeAugmentationCompIso_hom_snd g f p) ≫
        (representableSliceRestrictionIso (g ≫ f) p).hom
      let right := (representableSliceRestrictionIso g q).hom ≫
        Functor.whiskerLeft (Over.map g).op (representableSliceRestrictionIso f p).hom ≫
        (representableSliceRestrictionCompIso g f R).hom
      ∃ z : ((pullback (Functor.whiskerLeft (Over.forget (⊥ : Opens (Fin 3))).op qg)
          (representableSliceSection (⊥ : Opens (Fin 3)))).obj (op T)) _⦋0⦌,
        (left.app (op T)).app (op ⦋0⦌) z = (right.app (op T)).app (op ⦋0⦌) z ∧
        ((representableSliceAugmentation p ≫ representableSliceSection twoPoints).app
          (op ((Over.map (g ≫ f)).obj T))).app (op ⦋0⦌) ((right.app (op T)).app (op ⦋0⦌) z) =
            g ≫ f := by
  refine ⟨?_, ?_⟩
  · intro h
    let := h
    exact (inv emptyIntoSingleton).le (show (0 : Fin 3) ∈ singletonOpen 0 by simp [singletonOpen])
  obtain ⟨_, W, p, hp, hW, z, _, _, _⟩ := properOpenSliceAugmentationRestriction
  let f := singletonIntoTwoPoints
  let g := emptyIntoSingleton
  let T := Over.mk (𝟙 (⊥ : Opens (Fin 3)))
  let q := representableBaseChangeAugmentation f p
  let S := pullback (Functor.whiskerLeft (Over.forget (singletonOpen 0)).op q)
    (representableSliceSection (singletonOpen 0))
  let t : (Over.map g).obj T ⟶ singletonTerminal := Over.mkIdTerminal.from _
  let z' := ((representableSliceRestrictionIso g q).inv.app (op T)).app (op ⦋0⦌)
    ((S.map t.op).app (op ⦋0⦌) z)
  refine ⟨W, p, hp, hW, z', ?_, ?_⟩
  · exact congrArg (fun m ↦ (m.app (op T)).app (op ⦋0⦌) z') (representableSliceRestrictionIso_comp g f p)
  · exact (representableSliceSection_app ((Over.map (g ≫ f)).obj T) _ _).trans (Category.id_comp _)

private noncomputable abbrev sliceInclusion : SliceHyp ⟶ presheaves (nerve (Over twoPoints)) :=
  (hypercompletion SliceShv).ι ≫
  (SiteSheaves.sheavesOnSite (nerveTopology SliceJ)).ι
local notation "H" => SimplicialGeometricHomotopyCategory
local notation "vertex" => SimplicialMap.homotopyEnrichmentVertex

/-- The same augmentation, which has no strict section on the proper open, tests the
coefficient-unit equation with the constant two-point Kan presheaf on its slice. -/
private theorem properOpenSliceMappingTest :
    ∃ (W : (Opens (Fin 3))ᵒᵖ ⥤ SSet.{0}) (p : W ⟶ representableSSet twoPoints)
      (a : presheaves (nerve (Over twoPoints)) ⟶ SliceShv) (L : SliceShv ⟶ SliceHyp)
      (η : AdjunctionUnitTransformation (a ≫ L) sliceInclusion),
      η.IsUnit ∧
      let R := pullback (Functor.whiskerLeft (Over.forget twoPoints).op p)
        (representableSliceSection twoPoints)
      IsEmpty (representableSSet (Over.mk (𝟙 twoPoints)) ⟶ R) ∧
      let U := completedHypercoverPresheaf R
      let B := completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 twoPoints)))
      let K := presheaves.const (nerve (Over twoPoints)) (discreteKan Bool)
      let z := (a ≫ L).app (op ⦋0⦌) K
      let e := completedHypercoverAugmentation (representableSliceAugmentation p)
      ∃ comparison : (vertex _ U ⟶[H] vertex _ K) ⟶
          (vertex _ ((a ≫ L).app (op ⦋0⦌) B) ⟶[H] vertex _ z),
        comparison ≫ homotopyHomPrecompose (homotopyEnrichmentEdge (e.map (a ≫ L))) (vertex _ z) =
          homotopyHomMap (a ≫ L) (x := U) (y := K) rfl rfl ∧
        comparison ≫ η.geometricHomMap B z ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e)
            (vertex _ (sliceInclusion.app (op ⦋0⦌) z)) =
          homotopyHomPostcompose (vertex _ U) (homotopyEnrichmentEdge (η.component K)) := by
  obtain ⟨_, W, p, _, _, hp, hNoSection, _⟩ := properOpenSliceAugmentation
  obtain ⟨a, ha, _⟩ := exists_topologicalLocalization_sheavesOnSite (nerveTopology SliceJ)
  let : (SliceShv : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  let : (SliceHyp : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, hL⟩ := (isInfinityTopos_sheavesOnSite
    (nerveTopology SliceJ)).exists_accessibleLeftExactLocalization_hypercompletion
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation
    (a ≫ L) sliceInclusion).1 (isQuasicategoryLeftAdjoint_comp _ _ _ _ ha.adjunction hL.adjunction)
  obtain ⟨_, _, comparison, hcomparison, _⟩ := existsUnique_representableSliceMappingTest J₃ hp.1
    ha.adjunction hL.adjunction ha.leftExact hL.leftExact η hη
    (presheaves.const (nerve (Over twoPoints)) (discreteKan Bool))
  exact ⟨W, p, a, L, η, hη, hNoSection, comparison, hcomparison⟩

local notation "SmallSliceJ" => GrothendieckTopology.over J₃ (singletonOpen 0)
local notation "SmallSliceShv" =>
  SSet.Subcomplex.toSSet (SiteSheaves.sheavesOnSite (nerveTopology SmallSliceJ))
local notation "SmallSliceHyp" => SSet.Subcomplex.toSSet (hypercompletion SmallSliceShv)
private noncomputable abbrev smallSliceInclusion :
    SmallSliceHyp ⟶ presheaves (nerve (Over (singletonOpen 0))) :=
  (hypercompletion SmallSliceShv).ι ≫
    (SiteSheaves.sheavesOnSite (nerveTopology SmallSliceJ)).ι

set_option maxHeartbeats 1400000 in
/-- The two stage mates and inverse coefficient comparison for restriction to the proper singleton,
with refinement to the identity hypercover and the strict augmentation pasting along the empty-open inclusion. -/
private theorem properOpenSliceRestrictedMappingReadback :
    ¬ IsIso singletonIntoTwoPoints ∧
    ∃ (W : (Opens (Fin 3))ᵒᵖ ⥤ SSet.{0}) (p : W ⟶ representableSSet twoPoints)
      (a : presheaves (nerve (Over twoPoints)) ⟶ SliceShv) (L : SliceShv ⟶ SliceHyp)
      (aY : presheaves (nerve (Over (singletonOpen 0))) ⟶ SmallSliceShv)
      (LY : SmallSliceShv ⟶ SmallSliceHyp)
      (η : AdjunctionUnitTransformation (a ≫ L) sliceInclusion)
      (θ : AdjunctionUnitTransformation (aY ≫ LY) smallSliceInclusion),
      let f := singletonIntoTwoPoints
      let F := a ≫ L
      let ρ := presheaves.restrict (nerveMap (Over.map f))
      let FY := aY ≫ LY
      let G := ρ ≫ FY
      let T := sliceInclusion ≫ G
      let β := (representableSliceReflectorUnitComparison J₃ f aY LY η).toSimplicialObjectHomotopy
      let R := pullback (Functor.whiskerLeft (Over.forget twoPoints).op p)
        (representableSliceSection twoPoints)
      let U := completedHypercoverPresheaf R
      let B := completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 twoPoints)))
      let K := presheaves.const (nerve (Over twoPoints)) (discreteKan Bool)
      let z := F.app (op ⦋0⦌) K
      let e := completedHypercoverAugmentation (representableSliceAugmentation p)
      IsEmpty (representableSSet (Over.mk (𝟙 twoPoints)) ⟶ R) ∧
      StrictLocalAcyclic SmallSliceJ
        (representableSliceAugmentation (representableBaseChangeAugmentation f p)) ∧
      IsIso (homMk ((completedHypercoverAugmentation
        (representableSliceAugmentation (representableBaseChangeAugmentation f p))).map (aY ≫ LY))) ∧
      let T₀ := completedPresheafFunctor (C := Over (singletonOpen 0))
      (T₀.mapIso (representableSliceRestrictionIso f p)).hom ≫
          homMk ((e.map ρ).ofEq (completedHypercoverPresheaf_restrict (Over.map f) R)
            (completedHypercoverPresheaf_restrict (Over.map f) (representableSSet (Over.mk (𝟙 twoPoints))))) =
        homMk (completedHypercoverAugmentation
          (representableSliceAugmentation (representableBaseChangeAugmentation f p))) ≫
          (T₀.mapIso (representableSliceRestrictionTargetIso f)).hom ∧
      let q := 𝟙 (representableSSet twoPoints)
      let hr : p ≫ q = p := Category.comp_id p
      let rX := representableSliceAugmentationMap p hr
      ((completedPresheafEdge rX).map ρ).ofEq
          (completedHypercoverPresheaf_restrict (Over.map f) _)
          (completedHypercoverPresheaf_restrict (Over.map f) _) =
        completedPresheafEdge (Functor.whiskerLeft (Over.map f).op rX) ∧
      let r := representableBaseChangeAugmentationMap f p hr
      (representableSliceAugmentationMap r (representableBaseChangeAugmentationMap_snd f p hr) ≫
        (representableSliceRestrictionIso f q).hom =
        (representableSliceRestrictionIso f p).hom ≫
          Functor.whiskerLeft (Over.map f).op (representableSliceAugmentationMap p hr)) ∧
      let g := emptyIntoSingleton
      (representableSliceAugmentationMap (representableBaseChangeAugmentationCompIso g f p).hom
          (representableBaseChangeAugmentationCompIso_hom_snd g f p) ≫
          (representableSliceRestrictionIso (g ≫ f) p).hom =
        (representableSliceRestrictionIso g (representableBaseChangeAugmentation f p)).hom ≫
          Functor.whiskerLeft (Over.map g).op (representableSliceRestrictionIso f p).hom ≫
          (representableSliceRestrictionCompIso g f R).hom) ∧
      homMk ((η.component K).map ρ) ≫
          homMk (θ.component (ρ.app (op ⦋0⦌) (sliceInclusion.app (op ⦋0⦌) z))) =
        homMk (θ.component (ρ.app (op ⦋0⦌) K)) ≫
          homMk ((Edge.ofSimplicialObjectHomotopy β K).map smallSliceInclusion) ∧
      IsIso (homMk (Edge.ofSimplicialObjectHomotopy β K)) ∧
      ∃ m : (vertex _ U ⟶[H] vertex _ K) ⟶ (vertex _ (F.app (op ⦋0⦌) B) ⟶[H] vertex _ z),
        m ≫ homotopyHomPrecompose (homotopyEnrichmentEdge (e.map F)) (vertex _ z) =
          homotopyHomMap F (x := U) (y := K) rfl rfl ∧
        let pY := representableBaseChangeAugmentation f p
        let eY := completedHypercoverAugmentation (representableSliceAugmentation pY)
        let UY := completedHypercoverPresheaf
          (pullback (Functor.whiskerLeft (Over.forget (singletonOpen 0)).op pY)
            (representableSliceSection (singletonOpen 0)))
        let BY := completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 (singletonOpen 0))))
        let KY := ρ.app (op ⦋0⦌) K
        let zY := FY.app (op ⦋0⦌) KY
        let zT := T.app (op ⦋0⦌) z
        ∃ (jU : Edge UY (ρ.app (op ⦋0⦌) U)) (jB : Edge BY (ρ.app (op ⦋0⦌) B))
          (i : (vertex _ (FY.app (op ⦋0⦌) BY) ⟶[H] vertex _ zY) ≅
            (vertex _ (FY.app (op ⦋0⦌) BY) ⟶[H] vertex _ zT))
          (mY : (vertex _ UY ⟶[H] vertex _ KY) ⟶ (vertex _ (FY.app (op ⦋0⦌) BY) ⟶[H] vertex _ zY)),
          homMk jU = (completedRepresentableSliceRestrictionSourceIso f p).hom ∧
          homMk jB = (completedRepresentableSliceRestrictionTargetIso f).hom ∧
          i.hom = homotopyHomPostcompose (vertex _ (FY.app (op ⦋0⦌) BY))
            (homotopyEnrichmentEdge (Edge.ofSimplicialObjectHomotopy β K)) ∧
          mY ≫ homotopyHomPrecompose (homotopyEnrichmentEdge (eY.map FY)) (vertex _ zY) =
            homotopyHomMap FY (x := UY) (y := KY) rfl rfl ∧
          homotopyHomMap ρ (x := U) (y := K) rfl rfl ≫
              homotopyHomPrecompose (homotopyEnrichmentEdge jU) (vertex _ KY) ≫ mY =
            m ≫ homotopyHomMap T (x := F.app (op ⦋0⦌) B) (y := z) rfl rfl ≫
              homotopyHomPrecompose (homotopyEnrichmentEdge (Edge.ofSimplicialObjectHomotopy β B))
                (vertex _ zT) ≫
              homotopyHomPrecompose (homotopyEnrichmentEdge (jB.map FY)) (vertex _ zT) ≫ i.inv ∧
          let V := completedHypercoverPresheaf
            (pullback (Functor.whiskerLeft (Over.forget twoPoints).op q) (representableSliceSection twoPoints))
          let qY := representableBaseChangeAugmentation f q
          let VY := completedHypercoverPresheaf
            (pullback (Functor.whiskerLeft (Over.forget (singletonOpen 0)).op qY)
              (representableSliceSection (singletonOpen 0)))
          let rY := representableSliceAugmentationMap r (representableBaseChangeAugmentationMap_snd f p hr)
          let aX := homotopyHomPrecompose (homotopyEnrichmentEdge (completedPresheafEdge rX)) (vertex _ K)
          ∃ (jV : Edge VY (ρ.app (op ⦋0⦌) V))
            (n : (vertex _ V ⟶[H] vertex _ K) ⟶ (vertex _ (F.app (op ⦋0⦌) B) ⟶[H] vertex _ z))
            (nY : (vertex _ VY ⟶[H] vertex _ KY) ⟶ (vertex _ (FY.app (op ⦋0⦌) BY) ⟶[H] vertex _ zY)),
            homMk jV = (completedRepresentableSliceRestrictionSourceIso f q).hom ∧
            n ≫ homotopyHomPrecompose (homotopyEnrichmentEdge
              ((completedHypercoverAugmentation (representableSliceAugmentation q)).map F)) (vertex _ z) =
              homotopyHomMap F (x := V) (y := K) rfl rfl ∧
            nY ≫ homotopyHomPrecompose (homotopyEnrichmentEdge
              ((completedHypercoverAugmentation (representableSliceAugmentation qY)).map FY)) (vertex _ zY) =
              homotopyHomMap FY (x := VY) (y := KY) rfl rfl ∧
            aX ≫ m = n ∧
            homotopyHomPrecompose (homotopyEnrichmentEdge (completedPresheafEdge rY)) (vertex _ KY) ≫ mY = nY ∧
            aX ≫ homotopyHomMap ρ (x := U) (y := K) rfl rfl ≫
                homotopyHomPrecompose (homotopyEnrichmentEdge jU) (vertex _ KY) ≫ mY =
              homotopyHomMap ρ (x := V) (y := K) rfl rfl ≫
                homotopyHomPrecompose (homotopyEnrichmentEdge jV) (vertex _ KY) ≫ nY := by
  obtain ⟨_, W, p, _, _, hp, hNoSection, _⟩ := properOpenSliceAugmentation
  obtain ⟨a, ha, _⟩ := exists_topologicalLocalization_sheavesOnSite (nerveTopology SliceJ)
  obtain ⟨aY, haY, _⟩ := exists_topologicalLocalization_sheavesOnSite (nerveTopology SmallSliceJ)
  let : (SliceShv : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  let : (SliceHyp : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, hL⟩ := (isInfinityTopos_sheavesOnSite
    (nerveTopology SliceJ)).exists_accessibleLeftExactLocalization_hypercompletion
  let : (SmallSliceShv : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  let : (SmallSliceHyp : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨LY, hLY⟩ := (isInfinityTopos_sheavesOnSite
    (nerveTopology SmallSliceJ)).exists_accessibleLeftExactLocalization_hypercompletion
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation
    (a ≫ L) sliceInclusion).1 (isQuasicategoryLeftAdjoint_comp _ _ _ _ ha.adjunction hL.adjunction)
  obtain ⟨θ, _⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation
    (aY ≫ LY) smallSliceInclusion).1
    (isQuasicategoryLeftAdjoint_comp _ _ _ _ haY.adjunction hLY.adjunction)
  let K := presheaves.const (nerve (Over twoPoints)) (discreteKan Bool)
  obtain ⟨jU, jB, i, hjU, hjB, hi, ht, htY, m, ⟨hm, mY, hmY, _⟩, _⟩ :=
    representableSliceMappingTest_restrict_mate J₃ singletonIntoTwoPoints hp.1
      ha.adjunction hL.adjunction haY.adjunction hLY.adjunction
      ha.leftExact hL.leftExact haY.leftExact hLY.leftExact η hη K
  have hq := (HypercoverFiniteRefinementExample.Split.id_isSplitHypercover twoPoints J₃).1
  obtain ⟨jV, _, _, hjV, _, _, _, _, n, ⟨hn, nY, hnY, _⟩, _⟩ :=
    representableSliceMappingTest_restrict_mate J₃ singletonIntoTwoPoints hq
      ha.adjunction hL.adjunction haY.adjunction hLY.adjunction
      ha.leftExact hL.leftExact haY.leftExact hLY.leftExact η hη K
  let f := singletonIntoTwoPoints
  let KY := (presheaves.restrict (nerveMap (Over.map f))).app (op ⦋0⦌) K
  have hr := Category.comp_id p
  have hx := representableSliceMappingTest_refinement p hr (a ≫ L) K ht m n hm hn
  have hy := representableSliceMappingTest_refinement (representableBaseChangeAugmentationMap f p hr)
    (representableBaseChangeAugmentationMap_snd f p hr) (aY ≫ LY) KY htY mY nY hmY.1 hnY.1
  have hxy := representableSliceMappingTest_restrict_refinement f p hr (aY ≫ LY) K htY
    jU jV mY nY hjU hjV hmY.1 hnY.1
  exact ⟨properOpenSliceAugmentationRestriction.1, W, p, a, L, aY, LY, η, θ, hNoSection,
    strictLocalAcyclic_representableSliceAugmentation J₃
      (strictLocalAcyclic_representableBaseChangeAugmentation J₃ singletonIntoTwoPoints hp.1.1),
    isIso_reflected_representableBaseChangeAugmentation J₃ singletonIntoTwoPoints hp.1
      haY.adjunction hLY.adjunction haY.leftExact hLY.leftExact,
    completedRepresentableSliceRestriction_coherent singletonIntoTwoPoints p,
    completedPresheafEdge_restrict (Over.map singletonIntoTwoPoints)
      (representableSliceAugmentationMap p (Category.comp_id p)),
    representableSliceRestrictionIso_naturality singletonIntoTwoPoints p (Category.comp_id p),
    representableSliceRestrictionIso_comp emptyIntoSingleton singletonIntoTwoPoints p,
    representableSliceReflectorUnitComparison_unit_square J₃ singletonIntoTwoPoints η θ K,
    isIso_representableSliceReflectorUnitComparison J₃ singletonIntoTwoPoints
      ha.adjunction hL.adjunction haY.adjunction hLY.adjunction η hη K,
    m, hm, jU, jB, i, mY, hjU, hjB, hi, hmY.1, hmY.2,
    jV, n, nY, hjV, hn, hnY.1, hx, hy, hxy⟩

private abbrev overlap : Opens (Fin 3) := ⊥

private def patch (b : Bool) := singletonOpen (if b then 1 else 0)

private def patchLeg (b : Bool) : patch b ⟶ twoPoints := homOfLE (by
  change ({if b then 1 else 0} : Set (Fin 3)) ⊆ {0, 1}
  cases b <;> simp)

local notation "OverlapJ" => GrothendieckTopology.over J₃ overlap
local notation "OverlapShv" => SSet.Subcomplex.toSSet (SiteSheaves.sheavesOnSite (nerveTopology OverlapJ))
local notation "OverlapHyp" => SSet.Subcomplex.toSSet (hypercompletion OverlapShv)

private noncomputable abbrev overlapInclusion :
    OverlapHyp ⟶ presheaves (nerve (Over overlap)) :=
  (hypercompletion OverlapShv).ι ≫
    (SiteSheaves.sheavesOnSite (nerveTopology OverlapJ)).ι

set_option maxHeartbeats 1200000 in
/-- Both Čech legs from the intersection of the two distinct patches give the
direct mate after transporting the twice restricted coefficient and the named unit. -/
private theorem properOpenSliceMateComposition :
    patch false ≠ patch true ∧ patch false ⊓ patch true = overlap ∧
    ∃ (W : (Opens (Fin 3))ᵒᵖ ⥤ SSet.{0}) (p : W ⟶ representableSSet twoPoints)
      (a : presheaves (nerve (Over twoPoints)) ⟶ SliceShv) (L : SliceShv ⟶ SliceHyp)
      (aZ : presheaves (nerve (Over overlap)) ⟶ OverlapShv) (LZ : OverlapShv ⟶ OverlapHyp)
      (η : AdjunctionUnitTransformation (a ≫ L) sliceInclusion)
      (θ : AdjunctionUnitTransformation (aZ ≫ LZ) overlapInclusion),
      η.IsUnit ∧ θ.IsUnit ∧ IsSplitHypercover J₃ p ∧
      let R := pullback (Functor.whiskerLeft (Over.forget twoPoints).op p)
        (representableSliceSection twoPoints)
      IsEmpty (representableSSet (Over.mk (𝟙 twoPoints)) ⟶ R) ∧
      let F := a ≫ L
      let HZ := aZ ≫ LZ
      let K := presheaves.const (nerve (Over twoPoints)) (discreteKan Bool)
      let U := completedHypercoverPresheaf R
      let B := completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 twoPoints)))
      let BZ := completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 overlap)))
      let z := F.app (op ⦋0⦌) K
      ∀ b : Bool,
        let f := patchLeg b
        let g : overlap ⟶ patch b := homOfLE bot_le
        let ρ := presheaves.restrict (nerveMap (Over.map (g ≫ f)))
        let T := sliceInclusion ≫ ρ ≫ HZ
        let β := (representableSliceReflectorUnitComparison J₃ (g ≫ f) aZ LZ η).toSimplicialObjectHomotopy
        let KZ := ρ.app (op ⦋0⦌) K
        let KI := (presheaves.restrict (nerveMap (Over.map g))).app (op ⦋0⦌)
          ((presheaves.restrict (nerveMap (Over.map f))).app (op ⦋0⦌) K)
        let h := representableSliceCoefficient_comp g f K
        let zI := HZ.app (op ⦋0⦌) KI
        let input := fun k ↦ (vertex _ (ρ.app (op ⦋0⦌) U) ⟶[H]
          vertex (presheaves (nerve (Over overlap))) k)
        let output := fun k ↦ (vertex _ (HZ.app (op ⦋0⦌) BZ) ⟶[H] vertex _ (HZ.app (op ⦋0⦌) k))
        let zZ := HZ.app (op ⦋0⦌) KZ
        let zT := T.app (op ⦋0⦌) z
        let q := representableBaseChangeAugmentation (g ≫ f) p
        let t := representableBaseChangeAugmentation g (representableBaseChangeAugmentation f p)
        let V := completedHypercoverPresheaf
          (pullback (Functor.whiskerLeft (Over.forget overlap).op q) (representableSliceSection overlap))
        let A := completedHypercoverPresheaf
          (pullback (Functor.whiskerLeft (Over.forget overlap).op t) (representableSliceSection overlap))
        ∃ (j : Edge A (ρ.app (op ⦋0⦌) U)) (i : Edge V (ρ.app (op ⦋0⦌) U))
          (k : Edge BZ (ρ.app (op ⦋0⦌) B))
          (c : (vertex _ (HZ.app (op ⦋0⦌) BZ) ⟶[H] vertex _ zZ) ≅
            (vertex _ (HZ.app (op ⦋0⦌) BZ) ⟶[H] vertex _ zT))
          (m : (vertex _ A ⟶[H] vertex _ KI) ⟶ output KI)
          (n : (vertex _ V ⟶[H] vertex _ KZ) ⟶ (vertex _ (HZ.app (op ⦋0⦌) BZ) ⟶[H] vertex _ zZ))
          (u : (vertex _ U ⟶[H] vertex _ K) ⟶ (vertex _ (F.app (op ⦋0⦌) B) ⟶[H] vertex _ z)),
          let G := mapHomotopyCategory (presheaves.restrict (nerveMap (Over.map g)))
          let jf := G.map (completedRepresentableSliceRestrictionSourceIso f p).hom
          let kf := G.map (completedRepresentableSliceRestrictionTargetIso f).hom
          homMk j = (completedRepresentableSliceRestrictionSourceIso g
              (representableBaseChangeAugmentation f p)).hom ≫
            jf ≫
            (completedRepresentableSliceRestrictionCompIso g f R).hom ∧
          homMk i = (completedRepresentableSliceRestrictionSourceIso (g ≫ f) p).hom ∧
          homMk k = (completedRepresentableSliceRestrictionTargetIso g).hom ≫
            kf ≫
            (completedRepresentableSliceRestrictionCompIso g f (representableSSet (Over.mk (𝟙 twoPoints)))).hom ∧
          c.hom = homotopyHomPostcompose (vertex _ (HZ.app (op ⦋0⦌) BZ))
            (homotopyEnrichmentEdge (Edge.ofSimplicialObjectHomotopy β K)) ∧
          u ≫ homotopyHomPrecompose (homotopyEnrichmentEdge
            ((completedHypercoverAugmentation (representableSliceAugmentation p)).map F)) (vertex _ z) =
            homotopyHomMap F (x := U) (y := K) rfl rfl ∧
          n ≫ homotopyHomPrecompose (homotopyEnrichmentEdge
            ((completedHypercoverAugmentation (representableSliceAugmentation q)).map HZ)) (vertex _ zZ) =
            homotopyHomMap HZ (x := V) (y := KZ) rfl rfl ∧
          (θ.component KI).ofEq h
              (congrArg (fun k ↦ overlapInclusion.app (op ⦋0⦌) (HZ.app (op ⦋0⦌) k)) h) =
            θ.component KZ ∧
          m ≫ homotopyHomPrecompose (homotopyEnrichmentEdge
            ((completedHypercoverAugmentation (representableSliceAugmentation t)).map HZ)) (vertex _ zI) =
            homotopyHomMap HZ (x := A) (y := KI) rfl rfl ∧
          m ≫ θ.geometricHomMap BZ zI ≫ homotopyHomPrecompose (homotopyEnrichmentEdge
              (completedHypercoverAugmentation (representableSliceAugmentation t)))
              (vertex _ (overlapInclusion.app (op ⦋0⦌) zI)) =
            homotopyHomPostcompose (vertex _ A) (homotopyEnrichmentEdge (θ.component KI)) ∧
          homotopyHomPrecompose (homotopyEnrichmentEdge j) (vertex _ KI) ≫
              m ≫ eqToHom (congrArg output h) =
            eqToHom (congrArg input h) ≫ homotopyHomPrecompose (homotopyEnrichmentEdge i) (vertex _ KZ) ≫ n ∧
          homotopyHomMap ρ (x := U) (y := K) rfl rfl ≫
              (eqToIso (congrArg input h)).inv ≫
              homotopyHomPrecompose (homotopyEnrichmentEdge j) (vertex _ KI) ≫
              m ≫ eqToHom (congrArg output h) =
            u ≫ homotopyHomMap T (x := F.app (op ⦋0⦌) B) (y := z) rfl rfl ≫
              homotopyHomPrecompose (homotopyEnrichmentEdge (Edge.ofSimplicialObjectHomotopy β B))
                (vertex _ zT) ≫
              homotopyHomPrecompose (homotopyEnrichmentEdge (k.map HZ)) (vertex _ zT) ≫ c.inv := by
  obtain ⟨_, W, p, _, _, hp, hNoSection, _⟩ := properOpenSliceAugmentation
  obtain ⟨a, ha, _⟩ := exists_topologicalLocalization_sheavesOnSite (nerveTopology SliceJ)
  obtain ⟨aZ, haZ, _⟩ := exists_topologicalLocalization_sheavesOnSite (nerveTopology OverlapJ)
  let : (SliceShv : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  let : (SliceHyp : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, hL⟩ := (isInfinityTopos_sheavesOnSite
    (nerveTopology SliceJ)).exists_accessibleLeftExactLocalization_hypercompletion
  let : (OverlapShv : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  let : (OverlapHyp : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨LZ, hLZ⟩ := (isInfinityTopos_sheavesOnSite
    (nerveTopology OverlapJ)).exists_accessibleLeftExactLocalization_hypercompletion
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation
    (a ≫ L) sliceInclusion).1 (isQuasicategoryLeftAdjoint_comp _ _ _ _ ha.adjunction hL.adjunction)
  obtain ⟨θ, hθ⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation
    (aZ ≫ LZ) overlapInclusion).1
    (isQuasicategoryLeftAdjoint_comp _ _ _ _ haZ.adjunction hLZ.adjunction)
  refine ⟨?_, ?_, W, p, a, L, aZ, LZ, η, θ, hη, hθ, hp, hNoSection, ?_⟩
  · intro h
    have hz : (0 : Fin 3) ∈ patch true := h ▸ (show (0 : Fin 3) ∈ patch false by simp [patch, singletonOpen])
    simp [patch, singletonOpen] at hz
  · ext x
    simp [patch, overlap, singletonOpen]
  · intro F HZ K U B BZ z b
    let f := patchLeg b
    let g : overlap ⟶ patch b := homOfLE bot_le
    obtain ⟨i, k, c, hi, hk, hc, _, _, u, ⟨hu, n, hn, _⟩, _⟩ :=
      representableSliceMappingTest_restrict_mate J₃ (g ≫ f) hp.1
        ha.adjunction hL.adjunction haZ.adjunction hLZ.adjunction
        ha.leftExact hL.leftExact haZ.leftExact hLZ.leftExact η hη K
    obtain ⟨_, j, hj, m, ⟨hm, hread, hcomp⟩, _⟩ :=
      representableSliceMappingTest_restrict_comp_coefficient J₃ g f hp.1
        haZ.adjunction hLZ.adjunction haZ.leftExact hLZ.leftExact θ hθ K
    have he := hcomp i n hi hn.1
    refine ⟨j, i, k, c, m, n, u, hj, hi,
      hk.trans (completedRepresentableSliceRestrictionTargetIso_comp g f), hc, hu, hn.1,
      representableSliceUnit_comp J₃ g f θ K, hm, hread, he, ?_⟩
    let ρ := presheaves.restrict (nerveMap (Over.map (g ≫ f)))
    let input := fun k ↦ (vertex _ (ρ.app (op ⦋0⦌) U) ⟶[H]
      vertex (presheaves (nerve (Over overlap))) k)
    let e := eqToIso (congrArg input (representableSliceCoefficient_comp g f K))
    have htransport := e.inv_comp_eq.mpr he
    exact (congrArg (homotopyHomMap (presheaves.restrict (nerveMap (Over.map (g ≫ f))))
      (x := completedHypercoverPresheaf (pullback (Functor.whiskerLeft (Over.forget twoPoints).op p)
        (representableSliceSection twoPoints))) (y := K) rfl rfl ≫ ·) htransport).trans hn.2

end HigherToposTheory.HypercoverReflectorFinalityExample
