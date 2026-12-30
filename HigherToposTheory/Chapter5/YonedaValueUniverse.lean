module

public import HigherToposTheory.Chapter5.PrintedYoneda
public import HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter5.CorepresentableColimits
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence
import LeanFormalizations.Quasicategories.EnrichedEquivalence
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter1.EnrichedExponentialComparison

/-!
# Enlarging the universe of the values of a spaces-valued diagram
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open Functor.LaxMonoidal (ε μ)
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open LeanFormalizations.Quasicategories.EnrichedEquivalence (congr_id congr_comp)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev L := SSet.uliftFunctor.{u + 1, u}
local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}
local instance (priority := 2000) : EnrichedCategory SSet.{u + 1} SSet.{u + 1} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u + 1}

private abbrev Comparison := simplicialULiftExpComparison.{u, u + 1}

private theorem comparison_comp (X Y Z : SSet.{u}) :
    (μ L ((ihom X).obj Y) ((ihom Y).obj Z) ≫ L.map (MonoidalClosed.comp X Y Z)) ≫ Comparison X Z =
      (Comparison X Y ⊗ₘ Comparison Y Z) ≫
        MonoidalClosed.comp (L.obj X) (L.obj Y) (L.obj Z) := by
  apply uncurry_injective
  rw [Category.assoc, uncurry_natural_left, uncurry_map_simplicialULiftExpComparison,
    uncurry_tensorHom_closedComp]
  conv_lhs => rw [comp_eq, uncurry_curry, compTranspose_eq]
  simp only [Functor.map_comp]
  rw [Functor.LaxMonoidal.associativity_inv_assoc, ← Functor.LaxMonoidal.μ_natural_left_assoc,
    ← comp_whiskerRight_assoc]
  simp only [simplicialULiftExpComparison, uncurry_curry]
  rfl

private theorem comparison_id (X : SSet.{u}) :
    (ε L ≫ L.map (MonoidalClosed.id X)) ≫ Comparison X X = MonoidalClosed.id (L.obj X) := by
  rw [← curry'_id, ← curry'_id]
  apply uncurry'_injective
  rw [uncurry'_curry', Category.assoc]
  change (ρ_ (L.obj X)).inv ≫ uncurry (ε L ≫ L.map (curry' (𝟙 X)) ≫ Comparison X X) = _
  rw [uncurry_natural_left, uncurry_map_simplicialULiftExpComparison,
    Functor.LaxMonoidal.right_unitality_inv_assoc, ← L.map_comp]
  change L.map (uncurry' (curry' (𝟙 X))) = _
  rw [uncurry'_curry', L.map_id]

set_option backward.isDefEq.respectTransparency false in
private def rawKanLift :
    EnrichedFunctor SSet.{u + 1} (simplicialEnrichmentULift.{u, u + 1} KanCat.{u}) KanCat.{u + 1} where
  obj X := ⟨L.obj X.obj, (kanComplex_ulift_iff X.obj).2 X.property⟩
  map X Y := Comparison X.obj Y.obj
  map_id X := comparison_id X.obj
  map_comp X Y Z := comparison_comp X.obj Y.obj Z.obj

private abbrev smallKan := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}
private abbrev largeKan := KanCat.{u + 1}

private def liftedPointIso :
    rawKanLift.obj (onePointSpace.{u} : smallKan) ≅ onePointSpace.{u + 1} := by
  refine ObjectProperty.isoMk (P := SSet.KanComplex.{u + 1}) (X := rawKanLift.obj (onePointSpace.{u} : smallKan))
    (Y := onePointSpace.{u + 1}) ?_
  change L.obj onePointSpace.{u}.obj ≅ onePointSpace.{u + 1}.obj
  let e : ULift.{u + 1} PUnit.{u + 1} ≃ PUnit.{u + 2} :=
    ⟨fun _ ↦ PUnit.unit, fun _ ↦ ULift.up PUnit.unit, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact NatIso.ofComponents (fun _ ↦ e.toIso) (fun _ ↦ rfl)

private def liftKanObj (X : smallKan) : largeKan := by
  classical
  exact if X = onePointSpace.{u} then onePointSpace.{u + 1} else rawKanLift.obj X

private def liftKanObjIso (X : smallKan) : rawKanLift.obj X ≅ liftKanObj X := by
  classical
  by_cases h : X = onePointSpace.{u}
  · subst X
    refine liftedPointIso ≪≫ eqToIso ?_
    unfold liftKanObj
    split
    · rfl
    · rename_i h
      exact (h rfl).elim
  · exact eqToIso (by simp [liftKanObj, h])

set_option backward.isDefEq.respectTransparency false in
/-- Simplicial universe lift on Kan values, with the one-point space sent
to the chosen one-point space of the receiving classifier. -/
def kanValueUniverseLift :
    EnrichedFunctor SSet.{u + 1} (simplicialEnrichmentULift.{u, u + 1} KanCat.{u}) KanCat.{u + 1} where
  obj := liftKanObj
  map X Y := rawKanLift.map X Y ≫ (Iso.eHomCongr _ (liftKanObjIso X) (liftKanObjIso Y)).hom
  map_id X := by
    rw [← Category.assoc, rawKanLift.map_id, congr_id]
  map_comp X Y Z := by
    rw [← Category.assoc, rawKanLift.map_comp, Category.assoc, congr_comp,
      tensorHom_comp_tensorHom_assoc]

/-- The Kan enrichment map is an isomorphism on every Hom. -/
theorem kanValueUniverseLift_isIso_map
    (X Y : simplicialEnrichmentULift.{u, u + 1} KanCat.{u}) :
    IsIso (kanValueUniverseLift.map X Y) := by
  let : IsIso (rawKanLift.map X Y) := isIso_simplicialULiftExpComparison X.obj Y.obj
  change IsIso (rawKanLift.map X Y ≫ (Iso.eHomCongr _ (liftKanObjIso X) (liftKanObjIso Y)).hom)
  infer_instance

/-- Enlarge the universe of the Kan values of a diagram in the space classifier. -/
def spacesValueUniverseLift :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u} ⟶ spaces.{u + 1} :=
  SSet.uliftFunctor.{u + 2, u + 1}.map
    (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv ≫
      liftedSimplicialNerveMap kanValueUniverseLift

section PrescribedObjects

variable {V A B D : Type*} [Category V] [MonoidalCategory V]
  [EnrichedCategory V A] [EnrichedCategory V B] [EnrichedCategory V D]

/-- A fully faithful enriched functor detects and lifts enriched functors
once the source object labels are specified. -/
private theorem existsUnique_enrichedLift
    (J : EnrichedFunctor V A B) (hJ : ∀ x y, IsIso (J.map x y))
    (T : EnrichedFunctor V D B) (g : D → A) (hg : ∀ x, J.obj (g x) = T.obj x) :
    ∃! F : EnrichedFunctor V D A, F.obj = g ∧ F.comp V J = T := by
  obtain ⟨obj, map, mapId, mapComp⟩ := T
  have he : obj = J.obj ∘ g := (funext hg).symm
  subst obj
  let m (x y : D) := map x y ≫ inv (J.map (g x) (g y))
  have hm (x y : D) : m x y ≫ J.map (g x) (g y) = map x y := by
    simp [m]
  have mi (x : D) : eId V x ≫ m x x = eId V (g x) := by
    apply (cancel_mono (J.map (g x) (g x))).1
    rw [Category.assoc, hm, mapId, J.map_id]
    rfl
  have mc (x y z : D) : eComp V x y z ≫ m x z = (m x y ⊗ₘ m y z) ≫ eComp V (g x) (g y) (g z) := by
    apply (cancel_mono (J.map (g x) (g z))).1
    rw [Category.assoc, hm, mapComp, Category.assoc, J.map_comp, tensorHom_comp_tensorHom_assoc, hm, hm]
    rfl
  refine ⟨⟨g, m, mi, mc⟩, ⟨rfl, ?_⟩, ?_⟩
  · refine EnrichedFunctor.ext V (fun _ ↦ rfl) (fun x y ↦ ?_)
    exact (Category.comp_id _).trans (hm x y)
  · rintro ⟨obj, m', mi', mc'⟩ ⟨hobj, h⟩
    change obj = g at hobj
    subst obj
    have he := eq_of_heq (EnrichedFunctor.mk.inj h).2
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) (fun x y ↦ ?_)
    rw [eqToHom_refl, Category.comp_id]
    exact (cancel_mono (J.map (g x) (g y))).1
      ((congrFun (congrFun he x) y).trans (hm x y).symm)

end PrescribedObjects

private abbrev U := SSet.uliftFunctor.{u + 2, u + 1}
private abbrev liftedKanNerve := U.obj (simplicialNerveFunctor.obj smallKan.{u})
private abbrev j := liftedSimplicialNerveMap kanValueUniverseLift.{u}

private theorem enrichedLift_ext
    {D : SmallSimplicialCategory.{u + 1}} {F G : D ⟶ smallKan}
    (ho : F.obj = G.obj) (hm : F.comp _ kanValueUniverseLift = G.comp _ kanValueUniverseLift) :
    F = G :=
  (existsUnique_enrichedLift kanValueUniverseLift kanValueUniverseLift_isIso_map
    (G.comp _ kanValueUniverseLift) G.obj (fun _ ↦ rfl)).unique ⟨ho, hm⟩ ⟨rfl, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem liftPointJoinSimplex {n : ℕ}
    (a : (Δ[0] : SSet.{u + 2}) ⟶ liftedKanNerve.{u})
    (b : (Δ[n] : SSet.{u + 2}) ⟶ liftedKanNerve.{u})
    (t : simplicialJoin (Δ[0] : SSet.{u + 2}) Δ[n] ⟶ spaces.{u + 1})
    (ht₀ : simplicialJoinInl _ _ ≫ t = a ≫ j) (ht₁ : simplicialJoinInr _ _ ≫ t = b ≫ j) :
    ∃! s : simplicialJoin (Δ[0] : SSet.{u + 2}) Δ[n] ⟶ liftedKanNerve.{u},
      simplicialJoinInl _ _ ≫ s = a ∧ simplicialJoinInr _ _ ≫ s = b ∧ s ≫ j = t := by
  let I := cosimplicialThickening.{u + 1}
  let e := simplicialJoinStdIso.{u + 2} 0 n
  let l := AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌
  let r := AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌
  let T : EnrichedFunctor SSet.{u + 1} (I.obj ⦋0 + n + 1⦌) largeKan :=
    SSet.yonedaEquiv (e.inv ≫ t)
  let a₀ : I.obj ⦋0⦌ ⟶ smallKan := (SSet.yonedaEquiv a).down
  let b₀ : I.obj ⦋n⦌ ⟶ smallKan := (SSet.yonedaEquiv b).down
  have he₀ : SSet.stdSimplex.map l ≫ e.inv = simplicialJoinInl _ _ := by
    rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have he₁ : SSet.stdSimplex.map r ≫ e.inv = simplicialJoinInr _ _ := by
    rw [← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₀ : (I.map l).comp SSet.{u + 1} T = a₀.comp _ kanValueUniverseLift := by
    change (spaces.{u + 1}.map l.op) (SSet.yonedaEquiv (e.inv ≫ t)) = _
    refine (SSet.yonedaEquiv_naturality l _).trans ?_
    rw [← Category.assoc, he₀, ht₀, SSet.yonedaEquiv_comp]
    rfl
  have h₁ : (I.map r).comp SSet.{u + 1} T = b₀.comp _ kanValueUniverseLift := by
    change (spaces.{u + 1}.map r.op) (SSet.yonedaEquiv (e.inv ≫ t)) = _
    refine (SSet.yonedaEquiv_naturality r _).trans ?_
    rw [← Category.assoc, he₁, ht₁, SSet.yonedaEquiv_comp]
    rfl
  have hl (i : I.obj ⦋0⦌) : (I.map l).obj i = ⟨⟨0⟩⟩ := by
    obtain ⟨⟨i⟩⟩ := i
    change SimplicialThickening.mk (ULift.up (l.toOrderHom i)) = _
    congr 2
    have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    subst i
    apply Fin.ext
    rw [AugmentedSimplexCategory.inl'_eval]
    rfl
  have hr (i : I.obj ⦋n⦌) : (I.map r).obj i = ⟨⟨i.as.down.succ.cast (by change n + 1 + 1 = 0 + n + 1 + 1; omega)⟩⟩ := by
    obtain ⟨⟨i⟩⟩ := i
    change SimplicialThickening.mk (ULift.up (r.toOrderHom i)) = _
    congr 2
    apply Fin.ext
    rw [AugmentedSimplexCategory.inr'_eval]
    change 1 + i.val = i.val + 1
    omega
  let g (i : I.obj ⦋0 + n + 1⦌) : smallKan :=
    Fin.cases (a₀.obj ⟨⟨0⟩⟩) (fun k ↦ b₀.obj ⟨⟨k.cast (by change 0 + n + 1 = n + 1; omega)⟩⟩) i.as.down
  have hg₀ (i : I.obj ⦋0⦌) : g ((I.map l).obj i) = a₀.obj i := by
    rw [hl]
    obtain ⟨⟨i⟩⟩ := i
    rw [Subsingleton.elim (α := Fin 1) i 0]
    rfl
  have hg₁ (i : I.obj ⦋n⦌) : g ((I.map r).obj i) = b₀.obj i := by
    rw [hr]
    rfl
  have cover (i : I.obj ⦋0 + n + 1⦌) :
      (∃ k, (I.map l).obj k = i) ∨ (∃ k, (I.map r).obj k = i) := by
    obtain ⟨⟨i⟩⟩ := i
    refine Fin.cases (Or.inl ⟨⟨⟨0⟩⟩, hl _⟩) (fun k ↦ Or.inr ⟨⟨⟨k.cast (by change 0 + n + 1 = n + 1; omega)⟩⟩, ?_⟩) i
    rw [hr]
    rfl
  have hg (i : I.obj ⦋0 + n + 1⦌) : kanValueUniverseLift.obj (g i) = T.obj i := by
    rcases cover i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [hg₀]
      exact (congrArg (fun F ↦ F.obj k) h₀).symm
    · rw [hg₁]
      exact (congrArg (fun F ↦ F.obj k) h₁).symm
  obtain ⟨F, ⟨hFobj, hF⟩, huniq⟩ :=
    existsUnique_enrichedLift kanValueUniverseLift kanValueUniverseLift_isIso_map T g hg
  let s : (Δ[0 + n + 1] : SSet.{u + 2}) ⟶ liftedKanNerve.{u} :=
    SSet.yonedaEquiv.symm (ULift.up F)
  have hs : SSet.yonedaEquiv s = ULift.up F := Equiv.apply_symm_apply _ _
  have hleft : (I.map l) ≫ F = a₀ := by
    apply enrichedLift_ext
    · exact funext (fun i ↦ (congrFun hFobj _).trans (hg₀ i))
    · change ((I.map l).comp _ F).comp _ kanValueUniverseLift = _
      rw [EnrichedFunctor.comp_assoc, hF, h₀]
  have hright : (I.map r) ≫ F = b₀ := by
    apply enrichedLift_ext
    · exact funext (fun i ↦ (congrFun hFobj _).trans (hg₁ i))
    · change ((I.map r).comp _ F).comp _ kanValueUniverseLift = _
      rw [EnrichedFunctor.comp_assoc, hF, h₁]
  refine ⟨e.hom ≫ s, ⟨?_, ?_, ?_⟩, ?_⟩
  · apply SSet.yonedaEquiv.injective
    have w : simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[n] ≫ e.hom = SSet.stdSimplex.map l :=
      simplicialJoinStdIso_inl 0 n
    rw [← Category.assoc, w, ← SSet.yonedaEquiv_naturality, hs]
    exact congrArg ULift.up hleft
  · apply SSet.yonedaEquiv.injective
    have w : simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[n] ≫ e.hom = SSet.stdSimplex.map r :=
      simplicialJoinStdIso_inr 0 n
    rw [← Category.assoc, w, ← SSet.yonedaEquiv_naturality, hs]
    exact congrArg ULift.up hright
  · apply (cancel_epi e.inv).mp
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, hs]
    exact hF
  · rintro s' ⟨hs₀, hs₁, hs'⟩
    apply (cancel_epi e.inv).mp
    rw [Iso.inv_hom_id_assoc]
    apply SSet.yonedaEquiv.injective
    rw [hs]
    let F' : I.obj ⦋0 + n + 1⦌ ⟶ smallKan := (SSet.yonedaEquiv (e.inv ≫ s')).down
    have h'₀ : I.map l ≫ F' = a₀ := by
      change (liftedKanNerve.{u}.map l.op (SSet.yonedaEquiv (e.inv ≫ s'))).down = _
      have w := SSet.yonedaEquiv_naturality l (e.inv ≫ s')
      rw [← Category.assoc, he₀, hs₀] at w
      exact congrArg ULift.down w
    have h'₁ : I.map r ≫ F' = b₀ := by
      change (liftedKanNerve.{u}.map r.op (SSet.yonedaEquiv (e.inv ≫ s'))).down = _
      have w := SSet.yonedaEquiv_naturality r (e.inv ≫ s')
      rw [← Category.assoc, he₁, hs₁] at w
      exact congrArg ULift.down w
    have h' : F'.comp _ kanValueUniverseLift = T := by
      change j.app _ (SSet.yonedaEquiv (e.inv ≫ s')) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hs']
    have ho : F'.obj = g := by
      funext i
      rcases cover i with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact (congrArg (fun F : _ ⟶ smallKan ↦ F.obj k) h'₀).trans (hg₀ k).symm
      · exact (congrArg (fun F : _ ⟶ smallKan ↦ F.obj k) h'₁).trans (hg₁ k).symm
    exact congrArg ULift.up (huniq F' ⟨ho, h'⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_joinExtensions_j (a : (Δ[0] : SSet.{u + 2}) ⟶ liftedKanNerve.{u}) :
    IsPullback (joinExtensionsPostcomp a j) (joinExtensionsProjection a)
      (joinExtensionsProjection (a ≫ j)) j := by
  apply IsPullback.of_forall_isPullback_app
  rintro ⟨⟨n⟩⟩
  apply (Types.isPullback_iff _ _ _ _).2
  refine ⟨congrArg (fun f : joinExtensions a ⟶ spaces.{u + 1} ↦ f.app (op ⦋n⦌))
    (joinExtensionsPostcomp_projection a j), ?_, ?_⟩
  · rintro x y ⟨h₀, h₁⟩
    let b := simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[n] ≫ x.right
    have h : y.right ≫ j = x.right ≫ j := congrArg (fun f : (joinExtensions (a ≫ j)).obj (op ⦋n⦌) ↦ f.right) h₀.symm
    have hb : simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[n] ≫ y.right = b :=
      SSet.yonedaEquiv.injective h₁.symm
    obtain ⟨_, _, huniq⟩ := liftPointJoinSimplex a b (x.right ≫ j)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) (Under.w x))) (Category.assoc _ _ _).symm
    exact Under.UnderMorphism.ext
      ((huniq x.right ⟨Under.w x, rfl, rfl⟩).trans (huniq y.right ⟨Under.w y, hb, h⟩).symm)
  · intro t b hb
    let b' : (Δ[n] : SSet.{u + 2}) ⟶ liftedKanNerve.{u} := SSet.yonedaEquiv.symm b
    have ht : simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[n] ≫ t.right = b' ≫ j := by
      apply SSet.yonedaEquiv.injective
      change (joinExtensionsProjection (a ≫ j)).app (op ⦋n⦌) t = SSet.yonedaEquiv (b' ≫ j)
      rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv b' = b from Equiv.apply_symm_apply _ _]
      exact hb
    obtain ⟨s, ⟨hs₀, hs₁, hs₂⟩, _⟩ := liftPointJoinSimplex a b' t.right (Under.w t) ht
    refine ⟨Under.homMk s hs₀, Under.UnderMorphism.ext hs₂, ?_⟩
    change SSet.yonedaEquiv (simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[n] ≫ s) = b
    exact (congrArg SSet.yonedaEquiv hs₁).trans (Equiv.apply_symm_apply _ _)

open scoped CategoryTheory.Prod

private abbrev liftPoint := uliftStdIso.{u + 1, u + 2} ⦋0⦌
private abbrev liftNerveIso :=
  U.mapIso (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).symm

private abbrev classifierPoint : (Δ[0] : SSet.{u + 2}) ⟶ liftedKanNerve.{u} :=
  (liftPoint.inv ≫ U.map onePointSpaceVertex.{u}) ≫ liftNerveIso.hom

set_option backward.isDefEq.respectTransparency false in
private theorem classifierPoint_j : classifierPoint.{u} ≫ j = onePointSpaceVertex.{u + 1} := by
  apply SSet.yonedaEquiv.injective
  apply (simplicialNerveVertexEquiv KanCat.{u + 1}).injective
  simp only [Category.assoc, SSet.yonedaEquiv_comp, EnrichedOver.yonedaEquiv_nervePoint]
  let e := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
  let x := e.inv.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})
  have hx : coherentNerveVertexEquiv smallKan x = onePointSpace.{u} := by
    rw [← simplicialNerveEnrichmentULiftIso_vertex KanCat.{u} x]
    change spaces.vertexEquiv (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) _)) = _
    rw [Iso.inv_hom_id_app_apply, spaces.vertexEquiv_ofKan]
  change kanValueUniverseLift.obj (x.obj ⟨⟨0⟩⟩) = onePointSpace.{u + 1}
  rw [← coherentNerveVertexEquiv_eval x, hx]
  exact ite_eq_left (Eq.refl (onePointSpace.{u} : smallKan))

/-- The classifier enlargement sends the specified point to the specified
point, after identifying the lifted standard simplex with the standard one. -/
theorem spacesValueUniverseLift_point :
    (uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map onePointSpaceVertex.{u} ≫
        spacesValueUniverseLift = onePointSpaceVertex.{u + 1} :=
  by
    change liftPoint.inv ≫ U.map onePointSpaceVertex.{u} ≫ liftNerveIso.hom ≫ j = _
    simpa only [classifierPoint, Category.assoc] using classifierPoint_j.{u}

set_option backward.isDefEq.respectTransparency false in
private theorem uliftJoinExtensionsIso_projection {K X : SSet.{u + 1}} (p : K ⟶ X) :
    (uliftJoinExtensionsIso.{u + 1, u + 2} p).hom ≫ joinExtensionsProjection (U.map p) =
      U.map (joinExtensionsProjection p) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let e := uliftJoinStdIso.{u + 1, u + 2} K d.unop
  let T := SSet.stdSimplex.{u + 1}.obj d.unop
  let δ := uliftStdIso.{u + 1, u + 2} d.unop
  have h : U.map (simplicialJoinInr K T) ≫ e.hom =
      δ.hom ≫ simplicialJoinInr (U.obj K) (SSet.stdSimplex.obj d.unop) := by
    change U.map (simplicialJoinInr K T) ≫
      ((uliftJoinIso.{u + 1, u + 2} K T).hom ≫ simplicialJoinBifunctor.map ((𝟙 _) ×ₘ δ.hom)) = _
    rw [← Category.assoc]
    exact (congrArg (fun f ↦ f ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ δ.hom))
      (uliftJoinIso_inr.{u + 1, u + 2} K T)).trans
      (simplicialJoinInr_naturality (𝟙 _) δ.hom)
  change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ e.inv ≫ U.map s.down.right) = _
  have h' : simplicialJoinInr _ _ ≫ e.inv = δ.inv ≫ U.map (simplicialJoinInr K T) := by
    rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, h, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, h', Category.assoc, ← U.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def reindexJoinIso {A B X : SSet.{u + 2}} (e : A ≅ B) (p : B ⟶ X) :
    joinExtensions p ≅ joinExtensions (e.hom ≫ p) := by
  let f := joinExtensionsRestrict e.hom p
  have : IsIso f := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    intro d
    apply (CategoryTheory.isIso_iff_bijective _).2
    let T := SSet.stdSimplex.{u + 2}.obj d.unop
    let k := simplicialJoinBifunctor.mapIso (e.prod (Iso.refl T))
    refine ⟨?_, ?_⟩
    · intro x y h
      have h' : k.hom ≫ x.right = k.hom ≫ y.right :=
        congrArg (fun z : (joinExtensions (e.hom ≫ p)).obj d ↦ z.right) h
      exact Under.UnderMorphism.ext ((cancel_epi k.hom).mp h')
    · intro y
      have hy : simplicialJoinInl B T ≫ k.inv ≫ y.right = p := by
        rw [← Category.assoc, show simplicialJoinInl B T ≫ k.inv =
          e.inv ≫ simplicialJoinInl A T from simplicialJoinInl_naturality _ _,
          Category.assoc, show simplicialJoinInl A T ≫ y.right = e.hom ≫ p from Under.w y,
          Iso.inv_hom_id_assoc]
      refine ⟨Under.homMk (k.inv ≫ y.right) hy, Under.UnderMorphism.ext ?_⟩
      exact k.hom_inv_id_assoc y.right
  exact asIso f

private def postcompJoinIso {A X Y : SSet.{u + 2}} (p : A ⟶ X) (e : X ≅ Y) :
    joinExtensions p ≅ joinExtensions (p ≫ e.hom) :=
  (joinExtensionsArrow A ⋙ Arrow.leftFunc).mapIso
    (Under.isoMk (f := Under.mk p) (g := Under.mk (p ≫ e.hom)) e rfl)

private abbrev liftedSmallPoint := U.map onePointSpaceVertex.{u}

private def pointedSliceLiftIso :
    U.obj (simplicialUndercategory onePointSpaceVertex.{u}) ≅ joinExtensions classifierPoint.{u} :=
  U.mapIso (simplicialUndercategoryIsoShared onePointSpaceVertex.{u}) ≪≫
    uliftJoinExtensionsIso.{u + 1, u + 2} onePointSpaceVertex.{u} ≪≫ reindexJoinIso liftPoint.symm liftedSmallPoint ≪≫
    postcompJoinIso (liftPoint.inv ≫ liftedSmallPoint) liftNerveIso

set_option backward.isDefEq.respectTransparency false in
private theorem pointedSliceLiftIso_projection :
    pointedSliceLiftIso.{u}.hom ≫ joinExtensionsProjection classifierPoint.{u} =
      U.map pointedSpacesProjection.{u} ≫ liftNerveIso.hom := by
  simp only [pointedSliceLiftIso, Iso.trans_hom, Category.assoc, Functor.mapIso_hom]
  change U.map (simplicialUndercategoryIsoShared onePointSpaceVertex.{u}).hom ≫
    (uliftJoinExtensionsIso.{u + 1, u + 2} onePointSpaceVertex.{u}).hom ≫
      joinExtensionsRestrict liftPoint.inv liftedSmallPoint ≫
        joinExtensionsPostcomp (liftPoint.inv ≫ liftedSmallPoint) liftNerveIso.hom ≫
          joinExtensionsProjection classifierPoint.{u} = _
  have w := joinExtensionsPostcomp_projection (liftPoint.inv ≫ liftedSmallPoint) liftNerveIso.hom
  change _ ≫ joinExtensionsProjection classifierPoint.{u} = _ at w
  rw [w, ← Category.assoc
    (joinExtensionsRestrict liftPoint.inv liftedSmallPoint), joinExtensionsRestrict_projection,
    ← Category.assoc (uliftJoinExtensionsIso onePointSpaceVertex.{u}).hom,
    uliftJoinExtensionsIso_projection, ← U.map_comp_assoc, simplicialUndercategoryIsoShared_projection]
  rfl

private def largerPointedSliceIso :
    joinExtensions (classifierPoint.{u} ≫ j) ≅ simplicialUndercategory onePointSpaceVertex.{u + 1} :=
  eqToIso (congrArg joinExtensions classifierPoint_j) ≪≫ (simplicialUndercategoryIsoShared _).symm

private theorem eqToIso_joinExtensions_projection {A X : SSet.{u + 2}}
    {p q : A ⟶ X} (h : p = q) :
    (eqToIso (congrArg joinExtensions h)).hom ≫ joinExtensionsProjection q =
      joinExtensionsProjection p := by
  subst q
  simp

/-- Lifting the pointed-spaces projection gives the point undercategory of the
lifted one-point space, over the lifted category of spaces. -/
def liftedPointedSpacesProjectionIso :
    Over.mk ((SSet.uliftFunctor.{u + 2, u + 1}).map pointedSpacesProjection.{u}) ≅
      Over.mk (simplicialUndercategoryProjection
        (SSet.const (ULift.up (spaces.ofKan onePointSpace.{u})) :
          (Δ[0] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u})) := by
  let p := onePointSpaceVertex.{u}
  let c : (Δ[0] : SSet.{u + 2}) ⟶ U.obj spaces.{u} :=
    SSet.const (ULift.up (spaces.ofKan onePointSpace.{u}))
  have hc : liftPoint.inv ≫ U.map p = c := by
    have hp : p = SSet.const (spaces.ofKan onePointSpace.{u}) :=
      (spaces.yonedaEquiv_symm_ofKan onePointSpace.{u}).symm
    rw [hp]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  let e := U.mapIso (simplicialUndercategoryIsoShared p) ≪≫
    uliftJoinExtensionsIso.{u + 1, u + 2} p ≪≫ reindexJoinIso liftPoint.symm (U.map p) ≪≫
      eqToIso (congrArg joinExtensions hc) ≪≫ (simplicialUndercategoryIsoShared c).symm
  refine Over.isoMk e ?_
  change e.hom ≫ simplicialUndercategoryProjection c = U.map pointedSpacesProjection.{u}
  simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, Functor.mapIso_hom]
  rw [← simplicialUndercategoryIsoShared_projection c, Iso.inv_hom_id_assoc,
    eqToIso_joinExtensions_projection hc]
  change U.map (simplicialUndercategoryIsoShared p).hom ≫
    (uliftJoinExtensionsIso.{u + 1, u + 2} p).hom ≫
      joinExtensionsRestrict liftPoint.inv (U.map p) ≫ joinExtensionsProjection (liftPoint.inv ≫ U.map p) = _
  rw [joinExtensionsRestrict_projection, uliftJoinExtensionsIso_projection,
    ← U.map_comp, simplicialUndercategoryIsoShared_projection]

private theorem largerPointedSliceIso_projection :
    largerPointedSliceIso.{u}.hom ≫ pointedSpacesProjection.{u + 1} =
      joinExtensionsProjection (classifierPoint.{u} ≫ j) := by
  simp only [largerPointedSliceIso, Iso.trans_hom, Category.assoc, Iso.symm_hom]
  have h : (simplicialUndercategoryIsoShared onePointSpaceVertex.{u + 1}).inv ≫
      pointedSpacesProjection.{u + 1} = joinExtensionsProjection onePointSpaceVertex.{u + 1} := by
    change _ ≫ simplicialUndercategoryProjection onePointSpaceVertex.{u + 1} = _
    rw [← simplicialUndercategoryIsoShared_projection, Iso.inv_hom_id_assoc]
  rw [h]
  exact eqToIso_joinExtensions_projection classifierPoint_j

private theorem isPullback_pointedSpacesValueUniverseLift :
    IsPullback
      (pointedSliceLiftIso.{u}.hom ≫ joinExtensionsPostcomp classifierPoint.{u} j ≫
        largerPointedSliceIso.{u}.hom)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map pointedSpacesProjection.{u})
      pointedSpacesProjection.{u + 1} spacesValueUniverseLift.{u} := by
  apply (isPullback_joinExtensions_j classifierPoint.{u}).of_iso
    pointedSliceLiftIso.symm largerPointedSliceIso liftNerveIso.symm (Iso.refl _)
  · simp
  · have h := congrArg (fun f ↦ pointedSliceLiftIso.inv ≫ f ≫ liftNerveIso.inv)
      pointedSliceLiftIso_projection.{u}
    simpa [Category.assoc] using h
  · rw [largerPointedSliceIso_projection, Iso.refl_hom, Category.comp_id]
  · simp [spacesValueUniverseLift]

/-- Pulling back the larger pointed classifier along the enlarged diagram
gives the simplicial universe lift of the original literal pointed pullback,
over the lifted index. -/
def pointedSpacesValueUniverseLiftPullbackIso {K : SSet.{u + 1}} (b : K ⟶ spaces.{u}) :
    Over.mk ((SSet.uliftFunctor.{u + 2, u + 1}).map (pullback.snd pointedSpacesProjection b)) ≅
      Over.mk (pullback.snd pointedSpacesProjection
        ((SSet.uliftFunctor.{u + 2, u + 1}).map b ≫ spacesValueUniverseLift)) := by
  let : PreservesLimitsOfShape WalkingCospan U.{u} := by
    unfold U SSet.uliftFunctor
    infer_instance
  let sq := ((IsPullback.of_hasPullback pointedSpacesProjection b).map U).paste_horiz
    isPullback_pointedSpacesValueUniverseLift
  exact Over.isoMk sq.isoPullback sq.isoPullback_hom_snd

/-- HTT 5.3.3.2 in the full classifier universe. Corepresentability is
witnessed by the printed Yoneda restriction in the enlarged values.
Contractibility concerns the apex of the given cocone in the original
classifier. -/
theorem isWeaklyContractible_colimitApex_of_enlargedPrintedYoneda
    {K : SSet.{u + 1}} (x : K _⦋0⦌)
    (q : simplicialRightCone K ⟶ spaces.{u}) (hq : IsColimitDiagram q)
    (hf : AreHomotopic
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (simplicialRightConeDiagram.app K ≫ q) ≫
        spacesValueUniverseLift) (printedCovariantYonedaRestriction x)) :
    IsWeaklyContractible (spaces.vertexEquiv (colimitConeApex q)).obj := by
  let b := simplicialRightConeDiagram.app K ≫ q
  let e := (Over.forget (U.obj K)).mapIso (pointedSpacesValueUniverseLiftPullbackIso b)
  have hLarge := isWeaklyContractible_pointedPullback_of_printedCovariantYoneda x hf
  have hSmall : IsWeaklyContractible (pullback pointedSpacesProjection b) :=
    (isWeaklyContractible_ulift_iff _).1 ((isWeaklyContractible_iff_of_iso e).2 hLarge)
  exact isWeaklyContractible_colimitApex_of_classifiedTotal q hq _ _
    (Relation.EqvGen.refl _) (Relation.EqvGen.refl _) hSmall

end

end HigherToposTheory
