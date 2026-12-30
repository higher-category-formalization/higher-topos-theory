module

public import HigherToposTheory.Chapter6.LTopEdges
public import HigherToposTheory.Chapter6.LTopPushouts
public import HigherToposTheory.Chapter6.SlicePushouts
public import HigherToposTheory.Chapter6.SliceClassifyingTopos
import HigherToposTheory.Chapter6.SliceInverseImages
import HigherToposTheory.Chapter6.LTopLimits
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SquareCorners
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter5.ArrowLimits
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanPullbackCospans

/-!
# Slices of ∞-topoi and pushouts in `LTop`

Let `f* : X ⟶ Y` be the inverse image functor of a geometric morphism of ∞-topoi and let `U` be an
object of `X`. The main theorem `exists_isPushoutSquare_lTop_slice` gives a pushout square
```
  X ⟶ X_{/U}
  ↓     ↓
  Y ⟶ Y_{/f*(U)}
```
in `LTop`, with left side `f*` and with the pullback functors `π*` and `ρ*` as horizontal sides.
This is [HTT Remark 6.3.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=637).

The right side is the edge of a functor `K : X_{/U} ⟶ Y_{/f*(U)}` which is induced by `f*` in the
following sense (`IsInducedOnSlices`). The composite `π* ≫ K` and the image under `K` of the
diagonal section `1 ⟶ π*(U)` form a pair which is equivalent to the pair of `f* ≫ ρ*` and the
diagonal section `1 ⟶ ρ*(f*(U))`. By the universal property of `X_{/U}`, two such functors
are equivalent (`IsInducedOnSlices.unique`).

## Proof

Inverse image functors `X_{/U} ⟶ Z` are the pairs of an inverse image functor `φ : X ⟶ Z` and a
section `1 ⟶ φ(U)`, by evaluation at the diagonal section `1 ⟶ π*(U)`
(`categoricalEquivalences_sectionComparison_slice`). For a fixed `U`, the pairs for `Y` and `f*(U)`
are the strict pullback of the pairs for `X` and `U`. This gives the homotopy pullback of mapping
spaces, but the square of functors commutes only up to equivalence.

So `X_{/U}` is replaced by an equivalent ∞-topos `M`. The functor `π*` and the diagonal section
together define a map to `X_{/U}` from `X` with an arrow attached at `U`. This map is factored as a
monomorphism followed by a trivial Kan fibration `M ⟶ X_{/U}`. Restriction along the monomorphism
`X ⟶ M` is an isofibration, so it gives Kan fibrations of mapping spaces. The section also extends
along the monomorphism, so the lower functor `M ⟶ Y_{/f*(U)}` can be chosen such that the square
commutes strictly (`exists_isPushoutSquare_slice`). At the end the corner `M` is replaced by
`X_{/U}`.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

open SliceClassification

noncomputable section

/-! ### Restriction along monomorphisms -/

private theorem categoricalEquivalences_iso_hom {A B : SSet.{u}} (e : A ≅ B) :
    categoricalEquivalences e.hom :=
  categoricalEquivalences.of_isIso _

private theorem isIsofibration_of_comp_mono {A B C : SSet.{u}} {f : A ⟶ B} {j : B ⟶ C} [Mono j]
    (h : quasicategoryIsofibrations (f ≫ j)) : quasicategoryIsofibrations f := by
  have key {K L : SSet.{u}} {a : K ⟶ L} (ha : HasLiftingProperty a (f ≫ j)) :
      HasLiftingProperty a f := by
    refine ⟨fun {s t} sq ↦ ?_⟩
    have sq' : CommSq s a (f ≫ j) (t ≫ j) := ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
    exact ⟨⟨⟨sq'.lift, sq'.fac_left,
      (cancel_mono j).1 (by rw [Category.assoc, sq'.fac_right])⟩⟩⟩
  rw [quasicategoryIsofibrations_iff, innerFibration_iff] at h ⊢
  exact ⟨fun _ _ a ha ↦ key (h.1 a ha), key h.2⟩

/-- A full subcategory which is closed under equivalences is included by an isofibration. -/
private theorem isIsofibration_fullSubcategory_ι {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (hP : ∀ {v w}, (v ≅ w) → P v → P w) :
    quasicategoryIsofibrations (fullSubcategory C P).ι := by
  refine (quasicategoryIsofibrations_iff _).2 ⟨innerFibration_fullSubcategory_ι P,
    ⟨fun {s b} sq ↦ ?_⟩⟩
  have h₀ : P (HomotopyCategory.mk (b.app (op ⦋0⦌) coherentIso.x₀)) := by
    have h := congrArg SSet.yonedaEquiv sq.w
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, coherentIso.sourceInclusion_eq_const,
      SSet.yonedaEquiv_const] at h
    rw [← h]
    exact (mem_fullSubcategory_obj_zero P _).1 (SSet.yonedaEquiv s).property
  have h₁ : P (HomotopyCategory.mk (b.app (op ⦋0⦌) coherentIso.x₁)) := by
    have : IsIso (HomotopyCategory.homMk coherentIso.hom.{u}) :=
      (isIso_homMk_iff_nonempty_invStruct _).2 ⟨coherentIso.invStructHom⟩
    exact hP ((mapHomotopyCategory b).mapIso (asIso (HomotopyCategory.homMk coherentIso.hom))) h₀
  have hb : Subcomplex.range b ≤ fullSubcategory C P := by
    refine range_le_fullSubcategory_of_vertices _ _ fun z ↦ ?_
    have hz : z = coherentIso.x₀ ∨ z = coherentIso.x₁ := by
      have hw : ∀ w : WalkingIso.{u}, w = WalkingIso.zero ∨ w = WalkingIso.one := by
        rintro ⟨⟨b⟩⟩
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact (hw (nerveEquiv z)).imp (nerveEquiv.injective ·) (nerveEquiv.injective ·)
    obtain rfl | rfl := hz
    · exact h₀
    · exact h₁
  exact ⟨⟨⟨Subcomplex.lift b hb, (cancel_mono (fullSubcategory C P).ι).1
    (by rw [Category.assoc, Subcomplex.lift_ι, sq.w]), Subcomplex.lift_ι _ _⟩⟩⟩

/-- Inverse image functors are closed under natural equivalences. -/
private theorem isIsofibration_inverseImageFunctors_ι {M Z : SSet.{u + 1}} [Z.Quasicategory]
    (hM : IsInfinityTopos.{u, u + 1} M) :
    quasicategoryIsofibrations (inverseImageFunctors M Z).ι := by
  have := functorSimplicialSet_quasicategory M Z
  obtain ⟨P, hP⟩ := exists_inverseImageFunctors_eq M Z
  have hP' (v : ((ihom M).obj Z) _⦋0⦌) : P (HomotopyCategory.mk v) ↔
      IsInverseImageFunctor ((functionSpaceVertexEquiv M Z).symm v) := by
    rw [← mem_inverseImageFunctors, hP, mem_fullSubcategory_obj_zero]
  rw [hP]
  refine isIsofibration_fullSubcategory_ι P fun {v w} e hv ↦ ?_
  obtain ⟨v, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective v
  obtain ⟨w, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective w
  obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv M Z).surjective v
  obtain ⟨g, rfl⟩ := (functionSpaceVertexEquiv M Z).surjective w
  refine (hP' _).2 ?_
  have hf := (hP' _).1 hv
  rw [Equiv.symm_apply_apply, isInverseImageFunctor_iff_isLTopMorphism hM] at hf ⊢
  refine (isLTopMorphism_iff_of_areHomotopic ?_).1 hf
  exact ⟨by
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact e⟩

/-- Restriction of inverse image functors along a monomorphism is an isofibration. -/
theorem isIsofibration_inverseImageRestriction {X M Z : SSet.{u + 1}} [Z.Quasicategory]
    (hM : IsInfinityTopos.{u, u + 1} M) {i : X ⟶ M} [Mono i] (hi : IsInverseImageFunctor i) :
    quasicategoryIsofibrations (inverseImageRestriction hi Z) := by
  apply isIsofibration_of_comp_mono (j := (inverseImageFunctors X Z).ι)
  rw [inverseImageRestriction_ι]
  exact quasicategoryIsofibrations.comp_mem _ _ (isIsofibration_inverseImageFunctors_ι hM)
    (quasicategoryIsofibrations_pre_of_mono i Z)

/-! ### Restriction along an equivalence -/

/-- Restrictions along equivalent functors are equivalent. -/
private theorem areHomotopic_pre {A B Z : SSet.{u}} [Z.Quasicategory] [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) :
    AreHomotopic ((pre f).app Z) ((pre g).app Z) := by
  have key (k : A ⟶ B) :
      (pre k).app Z = swapFamily (k ≫ swapFamily (𝟙 ((ihom B).obj Z))) := by
    rw [← swapFamily_pre, swapFamily_swapFamily, Category.id_comp]
  rw [key, key]
  exact areHomotopic_swapFamily (h.comp_right _)

/-- Restriction along an equivalence of ∞-topoi is an equivalence on inverse image functors. -/
private theorem categoricalEquivalences_inverseImageRestriction {A B Z : SSet.{u + 1}}
    [Z.Quasicategory] (hA : IsInfinityTopos.{u, u + 1} A) (hB : IsInfinityTopos.{u, u + 1} B)
    {t : A ⟶ B} (h : categoricalEquivalences t) (ht : IsInverseImageFunctor t) :
    categoricalEquivalences (inverseImageRestriction ht Z) := by
  have := IsInfinityTopos.quasicategory_ambient hA
  have := IsInfinityTopos.quasicategory_ambient hB
  have := quasicategory_inverseImageFunctors A Z
  have := quasicategory_inverseImageFunctors B Z
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse t).1 h
  rw [← areHomotopic_iff_functionSpaceIsoClass_eq] at h₁ h₂
  have hs : IsInverseImageFunctor s := by
    have hs' : categoricalEquivalences s := (categoricalEquivalences_iff_exists_inverse s).2
      ⟨t, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₂,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁⟩
    exact (isInverseImageFunctor_iff_isLTopMorphism hB s).2
      (isLTopMorphism_of_categoricalEquivalence hs')
  have key {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory] {a : C ⟶ D} {b : D ⟶ C}
      (ha : IsInverseImageFunctor a) (hb : IsInverseImageFunctor b)
      (hab : AreHomotopic (a ≫ b) (𝟙 C)) :
      AreHomotopic (inverseImageRestriction hb Z ≫ inverseImageRestriction ha Z)
        (𝟙 (inverseImageFunctors C Z : SSet.{u + 1})) := by
    refine areHomotopic_of_comp_fullSubcategory_ι (exists_inverseImageFunctors_eq C Z) ?_
    rw [Category.assoc, inverseImageRestriction_ι, inverseImageRestriction_ι_assoc,
      Category.id_comp]
    have h := (areHomotopic_pre (Z := Z) hab).comp_left (inverseImageFunctors C Z).ι
    rw [pre_id, pre_map] at h
    refine Eq.mpr (congrArg₂ AreHomotopic rfl ?_) h
    exact (Category.comp_id _).symm
  exact (categoricalEquivalences_iff_exists_inverse _).2 ⟨inverseImageRestriction hs Z,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (key hs ht h₂),
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (key ht hs h₁)⟩

/-! ### A model of the slice -/

private theorem mono_evalAtVertex_point (Z : SSet.{u}) (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    Mono (evalAtVertex x Z) := by
  refine ⟨fun {T} a b h ↦ uncurry_injective ?_⟩
  rw [comp_evalAtVertex, comp_evalAtVertex] at h
  have hT : CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) T ≫
      CartesianMonoidalCategory.lift (SSet.const x) (𝟙 T) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp, Category.comp_id]
  have := congrArg (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) T ≫ ·) h
  simpa only [← Category.assoc, hT, Category.id_comp] using this

/-- Encode a section pair as a single diagram on the space obtained by
attaching an interval with target U. Both restrictions are literal. -/
private theorem exists_sectionPairDiagram {X : SSet.{u + 1}} (U : X _⦋0⦌) (Z : SSet.{u + 1}) :
    let c := SSet.yonedaEquiv.symm U
    let v : (Δ[0] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) := stdSimplex.δ 0
    ∃ s : sectionPairs U Z ⟶ (ihom (pushout c v)).obj Z, Mono s ∧
      s ≫ (pre (pushout.inl c v)).app Z =
        pullback.snd (pointedObjectsTarget Z) (inverseImageEvaluation U Z) ≫ (inverseImageFunctors X Z).ι ∧
      s ≫ (pre (pushout.inr c v)).app Z =
        pullback.fst (pointedObjectsTarget Z) (inverseImageEvaluation U Z) ≫ (pointedObjects Z).ι := by
  intro c v
  have hP := isPullback_pre_of_isPushout (IsPushout.of_hasPushout c v) Z
  have hw : (pullback.snd (pointedObjectsTarget Z) (inverseImageEvaluation U Z) ≫
        (inverseImageFunctors X Z).ι) ≫ (pre c).app Z =
      (pullback.fst (pointedObjectsTarget Z) (inverseImageEvaluation U Z) ≫
        (pointedObjects Z).ι) ≫ (pre v).app Z := by
    have := mono_evalAtVertex_point Z (stdSimplex.obj₀Equiv.symm 0)
    apply (cancel_mono (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) Z)).1
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, pre_evaluation,
      pre_evaluation]
    have hc : c.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = U := by
      have h : SSet.yonedaEquiv c = U := Equiv.apply_symm_apply _ _
      rw [← h]
      exact congrArg (c.app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.injective
        (Subsingleton.elim (α := Fin 1) _ _))
    have hv : v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := by
      rw [show v = SSet.const (stdSimplex.obj₀Equiv.symm 1) from stdSimplex.δ_zero_eq_const]
      rfl
    rw [hc, hv]
    exact pullback.condition.symm
  let s : sectionPairs U Z ⟶ (ihom (pushout c v)).obj Z := hP.lift _ _ hw
  have hs : Mono s := by
    refine ⟨fun {T} f g h ↦ pullback.hom_ext ?_ ?_⟩
    · apply (cancel_mono (pointedObjects Z).ι).1
      have := congrArg (· ≫ (pre (pushout.inr c v)).app Z) h
      simpa only [Category.assoc, s, hP.lift_snd] using this
    · apply (cancel_mono (inverseImageFunctors X Z).ι).1
      have := congrArg (· ≫ (pre (pushout.inl c v)).app Z) h
      simpa only [Category.assoc, s, hP.lift_fst] using this
  exact ⟨s, hs, hP.lift_fst _ _ hw, hP.lift_snd _ _ hw⟩

/-- Let `α : o ⟶ p(U)` be an edge. The functor `p` factors as a monomorphism `i : X ⟶ M` and a
trivial fibration, such that `α` lifts to an edge `α'` of `M` and the restriction to `X` and `α'`
is an isofibration for functors to every quasicategory. -/
private theorem exists_sectionModel {X A : SSet.{u + 1}} (p : X ⟶ A) {U : X _⦋0⦌} {o : A _⦋0⦌}
    (α : Edge o (p.app (op ⦋0⦌) U)) :
    ∃ (M : SSet.{u + 1}) (i : X ⟶ M) (t : M ⟶ A) (o' : M _⦋0⦌)
      (α' : Edge o' (i.app (op ⦋0⦌) U)), Mono i ∧ trivialKanFibrations t ∧ i ≫ t = p ∧
      t.app (op ⦋0⦌) o' = o ∧ t.app (op ⦋1⦌) α'.edge = α.edge ∧
      ∀ (Z : SSet.{u + 1}) [Z.Quasicategory], IsInfinityTopos.{u, u + 1} M →
        ∀ (hi : IsInverseImageFunctor i) (ho : IsFinal M o'),
        quasicategoryIsofibrations (sectionComparison hi α' ho Z) := by
  let v : (Δ[0] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) := stdSimplex.δ 0
  let c : (Δ[0] : SSet.{u + 1}) ⟶ X := SSet.yonedaEquiv.symm U
  have hsq : c ≫ p = v ≫ SSet.yonedaEquiv.symm α.edge := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
    exact α.tgt_eq.symm
  let F := MorphismProperty.factorizationData
    (MorphismProperty.monomorphisms SSet.{u + 1}) trivialKanFibrations
    (pushout.desc p (SSet.yonedaEquiv.symm α.edge) hsq)
  let j := F.i
  have hj : Mono j := F.hi
  let a : (Δ[1] : SSet.{u + 1}) ⟶ F.Z := pushout.inr c v ≫ j
  have ha : a ≫ F.p = SSet.yonedaEquiv.symm α.edge := by
    rw [Category.assoc, F.fac, pushout.inr_desc]
  let α' : Edge (F.Z.δ 1 (SSet.yonedaEquiv a)) ((pushout.inl c v ≫ j).app (op ⦋0⦌) U) := by
    refine Edge.mk (SSet.yonedaEquiv a) rfl ?_
    have h : c ≫ pushout.inl c v ≫ j = v ≫ a := by
      rw [← Category.assoc, pushout.condition, Category.assoc]
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp] at h'
    exact h'.symm
  have hα' : F.p.app (op ⦋1⦌) α'.edge = α.edge := by
    have h := congrArg SSet.yonedaEquiv ha
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  have hv : Mono v := inferInstanceAs (Mono (stdSimplex.δ 0))
  have hinl : Mono (pushout.inl c v) :=
    (MorphismProperty.monomorphisms SSet.{u + 1}).of_isPushout (IsPushout.of_hasPushout c v)
      (MorphismProperty.monomorphisms.infer_property v)
  refine ⟨F.Z, pushout.inl c v ≫ j, F.p, _, α', mono_comp _ _, F.hp, ?_, ?_, hα', ?_⟩
  · rw [Category.assoc, F.fac, pushout.inl_desc]
  · exact (ConcreteCategory.congr_hom (F.p.naturality (SimplexCategory.δ (1 : Fin 2)).op)
      α'.edge).trans ((congrArg (A.δ 1) hα').trans α.src_eq)
  · intro Z _ hM hi ho
    have hP := isPullback_pre_of_isPushout (IsPushout.of_hasPushout c v) Z
    obtain ⟨s, hs, hs₁, hs₂⟩ := exists_sectionPairDiagram U Z
    apply isIsofibration_of_comp_mono (j := s)
    have h : sectionComparison hi α' ho Z ≫ s =
        (inverseImageFunctors F.Z Z).ι ≫ (pre j).app Z := by
      have hpre {A B C : SSet.{u + 1}} (a : A ⟶ B) (b : B ⟶ C) :
          (pre b).app Z ≫ (pre a).app Z = (pre (a ≫ b)).app Z := by
        rw [pre_map]
        rfl
      apply hP.hom_ext
      · rw [Category.assoc, hs₁, sectionComparison_snd_assoc, inverseImageRestriction_ι,
          Category.assoc, hpre]
      · rw [Category.assoc, hs₂, sectionComparison_fst_assoc,
          inverseImagePointedEvaluation_ι, Category.assoc, hpre]
        exact congrArg (fun k ↦ (inverseImageFunctors F.Z Z).ι ≫ (pre k).app Z)
          (Equiv.symm_apply_apply _ _)
    rw [h]
    exact quasicategoryIsofibrations.comp_mem _ _ (isIsofibration_inverseImageFunctors_ι hM)
      (quasicategoryIsofibrations_pre_of_mono j Z)

section SectionSquare

variable {X Y M D Z : SSet.{u + 1}} {g : X ⟶ Y} {i : X ⟶ M} {r : Y ⟶ D} {k : M ⟶ D}
  (hg : IsInverseImageFunctor g) (hi : IsInverseImageFunctor i) (hr : IsInverseImageFunctor r)
  (hk : IsInverseImageFunctor k) (w : g ≫ r = i ≫ k) {U : X _⦋0⦌} {o : M _⦋0⦌}
  (α : Edge o (i.app (op ⦋0⦌) U)) (ho : IsFinal M o)

include w in
private theorem square_vertex :
    k.app (op ⦋0⦌) (i.app (op ⦋0⦌) U) = r.app (op ⦋0⦌) (g.app (op ⦋0⦌) U) :=
  (ConcreteCategory.congr_hom (congr_app w (op ⦋0⦌)) U).symm

include w hi hr in
private theorem inverseImageRestriction_square :
    inverseImageRestriction hk Z ≫ inverseImageRestriction hi Z =
      inverseImageRestriction hr Z ≫ inverseImageRestriction hg Z := by
  apply (cancel_mono (inverseImageFunctors X Z).ι).1
  simp only [Category.assoc, inverseImageRestriction_ι, inverseImageRestriction_ι_assoc]
  have h {A B C : SSet.{u + 1}} (a : A ⟶ B) (b : B ⟶ C) :
      (pre b).app Z ≫ (pre a).app Z = (pre (a ≫ b)).app Z := by
    rw [pre_map]
    rfl
  rw [h, h, w]

/-- The image under `k` of a section over `M`, as a section over `D`. -/
private def squareSection : Edge (k.app (op ⦋0⦌) o) (r.app (op ⦋0⦌) (g.app (op ⦋0⦌) U)) :=
  (α.map k).ofEq rfl (square_vertex w)

private theorem squareSection_edge : (squareSection w α).edge = k.app (op ⦋1⦌) α.edge := by
  rfl

/-- The comparison functors to the pairs of an inverse image functor and a section are compatible
with a strictly commutative square. -/
private theorem sectionComparison_square {m : sectionPairs (g.app (op ⦋0⦌) U) Z ⟶ sectionPairs U Z}
    (h₁ : m ≫ pullback.fst _ _ = pullback.fst _ _)
    (h₂ : m ≫ pullback.snd _ _ = pullback.snd _ _ ≫ inverseImageRestriction hg Z) :
    inverseImageRestriction hk Z ≫ sectionComparison hi α ho Z =
      sectionComparison hr (squareSection w α) (hk.isFinal ho) Z ≫ m := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, h₁, sectionComparison_fst, sectionComparison_fst]
    apply (cancel_mono (pointedObjects Z).ι).1
    rw [Category.assoc, inverseImagePointedEvaluation_ι, inverseImagePointedEvaluation_ι,
      inverseImageRestriction_ι_assoc]
    refine congrArg (_ ≫ ·) ?_
    have h : SSet.yonedaEquiv.symm (squareSection w α).edge = SSet.yonedaEquiv.symm α.edge ≫ k := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    rw [h, pre_map]
    rfl
  · rw [Category.assoc, Category.assoc, h₂, sectionComparison_snd, sectionComparison_snd_assoc]
    exact inverseImageRestriction_square hg hi hr hk w

/-- The pairs on maximal Kan complexes. -/
private theorem isPullback_core_sectionPairs (hZ : IsInfinityTopos.{u, u + 1} Z)
    {m : sectionPairs (g.app (op ⦋0⦌) U) Z ⟶ sectionPairs U Z}
    (hm : IsPullback m (pullback.snd _ _) (pullback.snd _ _) (inverseImageRestriction hg Z)) :
    IsPullback (equivalenceCoreMap m)
      (equivalenceCoreMap (pullback.snd (pointedObjectsTarget Z) (inverseImageEvaluation _ Z)))
      (equivalenceCoreMap (pullback.snd (pointedObjectsTarget Z) (inverseImageEvaluation U Z)))
      (inverseImageCoreRestriction hg Z) := by
  have := IsInfinityTopos.quasicategory_ambient hZ
  have := quasicategory_inverseImageFunctors X Z
  have := quasicategory_inverseImageFunctors Y Z
  have : (sectionPairs U Z).Quasicategory := quasicategory_sectionPairs hZ U
  have : (sectionPairs (g.app (op ⦋0⦌) U) Z).Quasicategory := quasicategory_sectionPairs hZ _
  refine IsPullback.of_right (h₁₂ := (equivalenceCore _).ι) (h₂₂ := (equivalenceCore _).ι)
    (v₁₃ := pullback.snd _ _) ?_ ?_
    (isLeftFibration_sectionPairs_snd hZ U).isPullback_equivalenceCoreMap
  · rw [inverseImageCoreRestriction, equivalenceCoreMap_ι, equivalenceCoreMap_ι]
    exact (isLeftFibration_sectionPairs_snd hZ _).isPullback_equivalenceCoreMap.paste_horiz hm
  · exact (equivalenceCoreFunctor.map_comp m _).symm.trans
      ((congrArg equivalenceCoreMap hm.w).trans (equivalenceCoreFunctor.map_comp _ _))

/-- **The homotopy pullback of mapping spaces.** Suppose that inverse image functors `M ⟶ Z` are the
pairs of `φ : X ⟶ Z` and an arrow `1 ⟶ φ(U)`, and that inverse image functors `D ⟶ Z` are the pairs
of `ψ : Y ⟶ Z` and an arrow `1 ⟶ ψ(g(U))`, by the same section. Then the mapping space from `D` is
the strict pullback of the ones from `M` and `Y`, if the restriction from `M` to `X` is a
fibration. -/
private theorem exists_map_pullback_core [M.Quasicategory] [D.Quasicategory]
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    (hfib : Fibration (inverseImageCoreRestriction hi Z))
    (hM : categoricalEquivalences (sectionComparison hi α ho Z))
    (hD : categoricalEquivalences
      (sectionComparison hr (squareSection w α) (hk.isFinal ho) Z)) :
    ∃ c : inverseImageCore D Z ⟶
        pullback (inverseImageCoreRestriction hi Z) (inverseImageCoreRestriction hg Z),
      HasSimplicialHomotopyInverse c ∧
      c ≫ pullback.fst _ _ = inverseImageCoreRestriction hk Z ∧
      c ≫ pullback.snd _ _ = inverseImageCoreRestriction hr Z := by
  have := IsInfinityTopos.quasicategory_ambient hZ
  have := quasicategory_inverseImageFunctors X Z
  have := quasicategory_inverseImageFunctors Y Z
  have := quasicategory_inverseImageFunctors M Z
  have := quasicategory_inverseImageFunctors D Z
  have : (sectionPairs U Z).Quasicategory := quasicategory_sectionPairs hZ U
  have : (sectionPairs (g.app (op ⦋0⦌) U) Z).Quasicategory := quasicategory_sectionPairs hZ _
  have := kanComplex_inverseImageCore X Z
  have := kanComplex_inverseImageCore Y Z
  have := kanComplex_inverseImageCore M Z
  have := kanComplex_inverseImageCore D Z
  have := equivalenceCore_kanComplex (sectionPairs U Z)
  have := equivalenceCore_kanComplex (sectionPairs (g.app (op ⦋0⦌) U) Z)
  obtain ⟨m, h₁, hm⟩ := exists_isPullback_sectionPairs hg U Z
  have hP := isPullback_core_sectionPairs hg hZ hm
  let q : (equivalenceCore (sectionPairs U Z) : SSet.{u + 1}) ⟶ inverseImageCore X Z :=
    equivalenceCoreMap (pullback.snd (pointedObjectsTarget Z) (inverseImageEvaluation U Z))
  have hq : Fibration q := (isLeftFibration_sectionPairs_snd hZ U).fibration_equivalenceCoreMap
  let Φ : inverseImageCore M Z ⟶ (equivalenceCore (sectionPairs U Z) : SSet.{u + 1}) :=
    equivalenceCoreMap (sectionComparison hi α ho Z)
  have hΦ : HasSimplicialHomotopyInverse Φ :=
    hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hM
  have hΦq : Φ ≫ q = inverseImageCoreRestriction hi Z :=
    (equivalenceCoreFunctor.map_comp _ _).symm.trans
      (congrArg equivalenceCoreMap (sectionComparison_snd _ _ _ _))
  let Ψ : inverseImageCore D Z ⟶
      (equivalenceCore (sectionPairs (g.app (op ⦋0⦌) U) Z) : SSet.{u + 1}) :=
    equivalenceCoreMap (sectionComparison hr (squareSection w α) (hk.isFinal ho) Z)
  have hΨ : HasSimplicialHomotopyInverse Ψ :=
    hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hD
  let c : inverseImageCore D Z ⟶
      pullback (inverseImageCoreRestriction hi Z) (inverseImageCoreRestriction hg Z) :=
    pullback.lift (inverseImageCoreRestriction hk Z) (inverseImageCoreRestriction hr Z)
      ((equivalenceCoreFunctor.map_comp _ _).symm.trans
        ((congrArg equivalenceCoreMap (inverseImageRestriction_square hg hi hr hk w)).trans
          (equivalenceCoreFunctor.map_comp _ _)))
  refine ⟨c, ?_, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  let e := kanPullbackMapOver Φ hΦq (inverseImageCoreRestriction hg Z)
  have he : HasSimplicialHomotopyInverse e :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanFibrations Φ hΦq _ hΦ
  have hce : c ≫ e = Ψ ≫ hP.isoPullback.hom := by
    apply pullback.hom_ext
    · refine Eq.trans ?_ ((congrArg (Ψ ≫ ·) hP.isoPullback_hom_fst).symm.trans
        (Category.assoc _ _ _).symm)
      refine (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Φ) (pullback.lift_fst _ _ _)).trans ?_)
      exact (equivalenceCoreFunctor.map_comp _ _).symm.trans ((congrArg equivalenceCoreMap
        (sectionComparison_square hg hi hr hk w α ho h₁ hm.w)).trans
          (equivalenceCoreFunctor.map_comp _ _))
    · refine Eq.trans ?_ ((congrArg (Ψ ≫ ·) hP.isoPullback_hom_snd).symm.trans
        (Category.assoc _ _ _).symm)
      refine (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine (pullback.lift_snd _ _ _).trans ?_
      exact (congrArg equivalenceCoreMap (sectionComparison_snd _ _ _ _)).symm.trans
        (equivalenceCoreFunctor.map_comp _ _)
  have : (pullback (inverseImageCoreRestriction hi Z)
      (inverseImageCoreRestriction hg Z)).KanComplex :=
    have := kanFibration_pullback_snd (inverseImageCoreRestriction hi Z)
      (inverseImageCoreRestriction hg Z)
    isFibrant_of_fibration (pullback.snd _ _)
  have : (pullback q (inverseImageCoreRestriction hg Z)).KanComplex :=
    have := kanFibration_pullback_snd q (inverseImageCoreRestriction hg Z)
    isFibrant_of_fibration (pullback.snd _ _)
  rw [← categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan] at he hΨ ⊢
  refine categoricalEquivalences.of_postcomp _ _ he ?_
  rw [hce]
  exact categoricalEquivalences.comp_mem _ _ hΨ
    (categoricalEquivalences_iso_hom hP.isoPullback)

end SectionSquare

/-! ### Vertices of the comparison functors -/

section Vertices

variable {X Y D Z : SSet.{u + 1}} {U : X _⦋0⦌}

/-- The comparison functor depends only on the underlying edge. -/
private theorem sectionComparison_congr {f : X ⟶ Y} (hf : IsInverseImageFunctor f) {o o' : Y _⦋0⦌}
    {α : Edge o (f.app (op ⦋0⦌) U)} {β : Edge o' (f.app (op ⦋0⦌) U)} (h : α.edge = β.edge)
    (ho : IsFinal Y o) (ho' : IsFinal Y o') :
    sectionComparison hf α ho Z = sectionComparison hf β ho' Z := by
  apply pullback.hom_ext
  · rw [sectionComparison_fst, sectionComparison_fst]
    apply (cancel_mono (pointedObjects Z).ι).1
    rw [inverseImagePointedEvaluation_ι, inverseImagePointedEvaluation_ι, h]
  · rw [sectionComparison_snd, sectionComparison_snd]

/-- The comparison functors to pairs are compatible with restriction along `t : M ⟶ A`. -/
private theorem inverseImageRestriction_comp_sectionComparison {M A : SSet.{u + 1}} {i : X ⟶ M}
    {t : M ⟶ A} {p : X ⟶ A} (hi : IsInverseImageFunctor i) (ht : IsInverseImageFunctor t)
    (hp : IsInverseImageFunctor p) (w : i ≫ t = p) {o' : M _⦋0⦌} {o : A _⦋0⦌}
    (α' : Edge o' (i.app (op ⦋0⦌) U)) {α : Edge o (p.app (op ⦋0⦌) U)}
    (h : t.app (op ⦋1⦌) α'.edge = α.edge) (ho' : IsFinal M o') (ho : IsFinal A o) :
    inverseImageRestriction ht Z ≫ sectionComparison hi α' ho' Z =
      sectionComparison hp α ho Z := by
  have hpre {A B C : SSet.{u + 1}} (a : A ⟶ B) (b : B ⟶ C) :
      (pre b).app Z ≫ (pre a).app Z = (pre (a ≫ b)).app Z := by
    rw [pre_map]
    rfl
  apply pullback.hom_ext
  · rw [Category.assoc, sectionComparison_fst, sectionComparison_fst]
    apply (cancel_mono (pointedObjects Z).ι).1
    rw [Category.assoc, inverseImagePointedEvaluation_ι, inverseImagePointedEvaluation_ι,
      inverseImageRestriction_ι_assoc, hpre]
    refine congrArg (fun b ↦ _ ≫ (pre b).app Z) (SSet.yonedaEquiv.injective ?_)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]
  · rw [Category.assoc, sectionComparison_snd, sectionComparison_snd]
    apply (cancel_mono (inverseImageFunctors X Z).ι).1
    rw [Category.assoc, inverseImageRestriction_ι, inverseImageRestriction_ι,
      inverseImageRestriction_ι_assoc, hpre, w]

private theorem pre_app_inverseImageVertex {A : SSet.{u + 1}} (a : A ⟶ Y) {F : Y ⟶ Z}
    (hF : IsInverseImageFunctor F) :
    ((inverseImageFunctors Y Z).ι ≫ (pre a).app Z).app (op ⦋0⦌) (inverseImageVertex hF) =
      functionSpaceVertexEquiv A Z (a ≫ F) := by
  refine (congrArg (((pre a).app Z).app (op ⦋0⦌)) (inverseImageVertex_val hF)).trans ?_
  exact functionSpaceVertexEquiv_pre a F

private theorem inverseImageRestriction_vertex {f : X ⟶ Y} (hf : IsInverseImageFunctor f)
    {F : Y ⟶ Z} (hF : IsInverseImageFunctor F) :
    (inverseImageRestriction hf Z).app (op ⦋0⦌) (inverseImageVertex hF) =
      inverseImageVertex (hf.comp hF) := by
  apply Subtype.ext
  refine (ConcreteCategory.congr_hom (congr_app (inverseImageRestriction_ι hf Z) (op ⦋0⦌))
    (inverseImageVertex hF)).trans ?_
  exact (pre_app_inverseImageVertex f hF).trans (inverseImageVertex_val _).symm

private theorem inverseImageVertex_injective {F G : Y ⟶ Z} {hF : IsInverseImageFunctor F}
    {hG : IsInverseImageFunctor G} (h : inverseImageVertex hF = inverseImageVertex hG) : F = G := by
  have h' := congrArg Subtype.val h
  rw [inverseImageVertex_val, inverseImageVertex_val] at h'
  exact (functionSpaceVertexEquiv Y Z).injective h'

private theorem exists_inverseImageVertex (v : (inverseImageFunctors Y Z : SSet.{u + 1}) _⦋0⦌) :
    ∃ (F : Y ⟶ Z) (hF : IsInverseImageFunctor F), inverseImageVertex hF = v :=
  ⟨(functionSpaceVertexEquiv Y Z).symm v.1, mem_inverseImageFunctors.1 v.2,
    Subtype.ext ((inverseImageVertex_val _).trans (Equiv.apply_symm_apply _ _))⟩

private theorem inverseImagePointedEvaluation_vertex {o y : Y _⦋0⦌} (α : Edge o y)
    (ho : IsFinal Y o) {F : Y ⟶ Z} (hF : IsInverseImageFunctor F) :
    ((inverseImagePointedEvaluation α ho Z).app (op ⦋0⦌) (inverseImageVertex hF)).1 =
      functionSpaceVertexEquiv _ _ (SSet.yonedaEquiv.symm (F.app (op ⦋1⦌) α.edge)) := by
  have h := ConcreteCategory.congr_hom
    (congr_app (inverseImagePointedEvaluation_ι α ho Z) (op ⦋0⦌)) (inverseImageVertex hF)
  refine Eq.trans h ((pre_app_inverseImageVertex _ hF).trans ?_)
  refine congrArg _ (SSet.yonedaEquiv.injective ?_)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **Existence of the lower functor.** If inverse image functors `M ⟶ D` are the pairs of an
inverse image functor `X ⟶ D` and a section, by a map which is also an isofibration, then for
`r : Y ⟶ D` and a section `β` of `r(g(U))` there is a functor `k : M ⟶ D` with `i ≫ k = g ≫ r` and
`k(α) = β`. -/
private theorem exists_functor_of_section {M : SSet.{u + 1}} (hD : IsInfinityTopos.{u, u + 1} D)
    {g : X ⟶ Y} (hg : IsInverseImageFunctor g) {i : X ⟶ M} (hi : IsInverseImageFunctor i)
    {r : Y ⟶ D} (hr : IsInverseImageFunctor r) {o : M _⦋0⦌} {α : Edge o (i.app (op ⦋0⦌) U)}
    (ho : IsFinal M o) {o' : D _⦋0⦌} (β : Edge o' (r.app (op ⦋0⦌) (g.app (op ⦋0⦌) U)))
    (ho' : IsFinal D o') (hM : categoricalEquivalences (sectionComparison hi α ho D))
    (hM' : quasicategoryIsofibrations (sectionComparison hi α ho D)) :
    ∃ (k : M ⟶ D) (_ : IsInverseImageFunctor k), g ≫ r = i ≫ k ∧
      k.app (op ⦋1⦌) α.edge = β.edge := by
  have := hD.quasicategory_ambient
  have : (sectionPairs U D).Quasicategory := quasicategory_sectionPairs hD U
  have hlift : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (sectionComparison hi α ho D) := by
    rw [← categoricalFibrations_inf_categoricalEquivalences]
    exact ⟨categoricalFibrations_of_quasicategoryIsofibrations hM', hM⟩
  have hsurj (v : (sectionPairs U D) _⦋0⦌) :
      ∃ w, (sectionComparison hi α ho D).app (op ⦋0⦌) w = v := by
    obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations
      (SSet.rlp_monomorphisms.{u + 1} ▸ hlift)
    exact ⟨s.app (op ⦋0⦌) v, ConcreteCategory.congr_hom (congr_app hs (op ⦋0⦌)) v⟩
  obtain ⟨m, h₁, h₂⟩ := exists_isPullback_sectionPairs hg U D
  have hid : IsInverseImageFunctor (𝟙 D) :=
    (isInverseImageFunctor_iff_isLTopMorphism hD _).2 (isLTopMorphism_id D)
  let x := inverseImageVertex hid
  obtain ⟨w, hw⟩ := hsurj (m.app (op ⦋0⦌) ((sectionComparison hr β ho' D).app (op ⦋0⦌) x))
  obtain ⟨k, hk, rfl⟩ := exists_inverseImageVertex w
  refine ⟨k, hk, ?_, ?_⟩
  · have h : (sectionComparison hr β ho' D ≫ m) ≫ pullback.snd _ _ =
        inverseImageRestriction hr D ≫ inverseImageRestriction hg D := by
      rw [Category.assoc, h₂.w, sectionComparison_snd_assoc]
    have e₁ := ConcreteCategory.congr_hom (congr_app (sectionComparison_snd hi α ho D) (op ⦋0⦌))
      (inverseImageVertex hk)
    have e₂ := ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) x
    have e₃ := congrArg ((pullback.snd (pointedObjectsTarget D)
      (inverseImageEvaluation U D)).app (op ⦋0⦌)) hw
    have e := (e₁.symm.trans e₃).trans e₂
    rw [inverseImageRestriction_vertex] at e
    have h' : i ≫ k = g ≫ r ≫ 𝟙 D :=
      inverseImageVertex_injective (hF := hi.comp hk) (hG := hg.comp (hr.comp hid))
        (e.trans ((congrArg _ (inverseImageRestriction_vertex hr _)).trans
          (inverseImageRestriction_vertex hg _)))
    rw [h', Category.comp_id]
  · have h : (sectionComparison hr β ho' D ≫ m) ≫ pullback.fst _ _ =
        inverseImagePointedEvaluation β ho' D := by
      rw [Category.assoc, h₁, sectionComparison_fst]
    have e₁ := ConcreteCategory.congr_hom (congr_app (sectionComparison_fst hi α ho D) (op ⦋0⦌))
      (inverseImageVertex hk)
    have e₂ := ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) x
    have e₃ := congrArg ((pullback.fst (pointedObjectsTarget D)
      (inverseImageEvaluation U D)).app (op ⦋0⦌)) hw
    have e := congrArg Subtype.val ((e₁.symm.trans e₃).trans e₂)
    rw [inverseImagePointedEvaluation_vertex, inverseImagePointedEvaluation_vertex] at e
    exact SSet.yonedaEquiv.symm.injective ((functionSpaceVertexEquiv _ _).injective e)

end Vertices

/-! ### Pairs of an inverse image functor and a section -/

section Pairs

variable {X A D Z : SSet.{u + 1}} {U : X _⦋0⦌}

private theorem sectionPairs_vertex_ext {v w : (sectionPairs U Z) _⦋0⦌}
    (h₁ : ((pullback.fst (pointedObjectsTarget Z) (inverseImageEvaluation U Z)).app (op ⦋0⦌) v).1 =
      ((pullback.fst (pointedObjectsTarget Z) (inverseImageEvaluation U Z)).app (op ⦋0⦌) w).1)
    (h₂ : (pullback.snd (pointedObjectsTarget Z) (inverseImageEvaluation U Z)).app (op ⦋0⦌) v =
      (pullback.snd (pointedObjectsTarget Z) (inverseImageEvaluation U Z)).app (op ⦋0⦌) w) :
    v = w := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg _ (Subtype.ext h₁)
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg _ h₂

private theorem sectionComparison_vertex_fst {f : X ⟶ A} (hf : IsInverseImageFunctor f) {o : A _⦋0⦌}
    (α : Edge o (f.app (op ⦋0⦌) U)) (ho : IsFinal A o) {F : A ⟶ Z} (hF : IsInverseImageFunctor F) :
    ((pullback.fst (pointedObjectsTarget Z) (inverseImageEvaluation U Z)).app (op ⦋0⦌)
      ((sectionComparison hf α ho Z).app (op ⦋0⦌) (inverseImageVertex hF))).1 =
        functionSpaceVertexEquiv _ _ (SSet.yonedaEquiv.symm (F.app (op ⦋1⦌) α.edge)) :=
  (congrArg Subtype.val (ConcreteCategory.congr_hom (congr_app (sectionComparison_fst hf α ho Z)
    (op ⦋0⦌)) (inverseImageVertex hF))).trans (inverseImagePointedEvaluation_vertex α ho hF)

private theorem sectionComparison_vertex_snd {f : X ⟶ A} (hf : IsInverseImageFunctor f) {o : A _⦋0⦌}
    (α : Edge o (f.app (op ⦋0⦌) U)) (ho : IsFinal A o) {F : A ⟶ Z} (hF : IsInverseImageFunctor F) :
    (pullback.snd (pointedObjectsTarget Z) (inverseImageEvaluation U Z)).app (op ⦋0⦌)
      ((sectionComparison hf α ho Z).app (op ⦋0⦌) (inverseImageVertex hF)) =
        inverseImageVertex (hf.comp hF) :=
  (ConcreteCategory.congr_hom (congr_app (sectionComparison_snd hf α ho Z) (op ⦋0⦌))
    (inverseImageVertex hF)).trans (inverseImageRestriction_vertex hf hF)

private theorem inverseImageVertex_congr {F G : X ⟶ Z} (hF : IsInverseImageFunctor F)
    (hG : IsInverseImageFunctor G) (h : F = G) : inverseImageVertex hF = inverseImageVertex hG := by
  subst h
  rfl

private theorem isInverseImageFunctor_id (hD : IsInfinityTopos.{u, u + 1} D) :
    IsInverseImageFunctor (𝟙 D) :=
  have := hD.quasicategory_ambient
  (isInverseImageFunctor_iff_isLTopMorphism hD _).2 (isLTopMorphism_id D)

/-- The pair of an inverse image functor `q : X ⟶ D` and an arrow `β : 1 ⟶ q(U)` with final source,
as an object of `sectionPairs U D`. -/
def sectionPair (hD : IsInfinityTopos.{u, u + 1} D) {q : X ⟶ D} (hq : IsInverseImageFunctor q)
    {o : D _⦋0⦌} (β : Edge o (q.app (op ⦋0⦌) U)) (ho : IsFinal D o) : (sectionPairs U D) _⦋0⦌ :=
  (sectionComparison hq β ho D).app (op ⦋0⦌) (inverseImageVertex (isInverseImageFunctor_id hD))

/-- The arrow of the pair `(q, β)` is `β`. -/
theorem sectionPair_fst (hD : IsInfinityTopos.{u, u + 1} D) {q : X ⟶ D}
    (hq : IsInverseImageFunctor q) {o : D _⦋0⦌} (β : Edge o (q.app (op ⦋0⦌) U)) (ho : IsFinal D o) :
    ((pullback.fst (pointedObjectsTarget D) (inverseImageEvaluation U D)).app (op ⦋0⦌)
      (sectionPair hD hq β ho)).1 = functionSpaceVertexEquiv _ _ (SSet.yonedaEquiv.symm β.edge) :=
  sectionComparison_vertex_fst hq β ho _

/-- The functor of the pair `(q, β)` is `q`. -/
theorem sectionPair_snd (hD : IsInfinityTopos.{u, u + 1} D) {q : X ⟶ D}
    (hq : IsInverseImageFunctor q) {o : D _⦋0⦌} (β : Edge o (q.app (op ⦋0⦌) U)) (ho : IsFinal D o) :
    (pullback.snd (pointedObjectsTarget D) (inverseImageEvaluation U D)).app (op ⦋0⦌)
      (sectionPair hD hq β ho) = inverseImageVertex hq :=
  (sectionComparison_vertex_snd hq β ho _).trans
    (inverseImageVertex_congr _ _ (Category.comp_id q))

/-- The comparison functor sends `F : A ⟶ D` to the pair of `p ≫ F` and `F(α)`. -/
theorem sectionComparison_inverseImageVertex (hD : IsInfinityTopos.{u, u + 1} D) {p : X ⟶ A}
    (hp : IsInverseImageFunctor p) {o : A _⦋0⦌} (α : Edge o (p.app (op ⦋0⦌) U)) (ho : IsFinal A o)
    {F : A ⟶ D} (hF : IsInverseImageFunctor F) :
    (sectionComparison hp α ho D).app (op ⦋0⦌) (inverseImageVertex hF) =
      sectionPair hD (hp.comp hF) (α.map F) (hF.isFinal ho) :=
  sectionPairs_vertex_ext ((sectionComparison_vertex_fst hp α ho hF).trans
    (sectionPair_fst hD (hp.comp hF) (α.map F) _).symm)
      ((sectionComparison_vertex_snd hp α ho hF).trans (sectionPair_snd hD _ _ _).symm)

private theorem sectionPair_congr (hD : IsInfinityTopos.{u, u + 1} D) {q q' : X ⟶ D}
    (hq : IsInverseImageFunctor q) (hq' : IsInverseImageFunctor q') {o o' : D _⦋0⦌}
    {β : Edge o (q.app (op ⦋0⦌) U)} {β' : Edge o' (q'.app (op ⦋0⦌) U)} (ho : IsFinal D o)
    (ho' : IsFinal D o') (h : q = q') (h' : β.edge = β'.edge) :
    sectionPair hD hq β ho = sectionPair hD hq' β' ho' :=
  sectionPairs_vertex_ext ((sectionPair_fst hD hq β ho).trans ((congrArg (fun e ↦
    functionSpaceVertexEquiv _ _ (SSet.yonedaEquiv.symm e)) h').trans
      (sectionPair_fst hD hq' β' ho').symm))
    ((sectionPair_snd hD _ _ _).trans ((inverseImageVertex_congr _ _ h).trans
      (sectionPair_snd hD _ _ _).symm))

private theorem areHomotopic_iff_nonempty_iso [Z.Quasicategory] {F G : A ⟶ Z}
    (hF : IsInverseImageFunctor F) (hG : IsInverseImageFunctor G) : AreHomotopic F G ↔
      Nonempty (HomotopyCategory.mk (inverseImageVertex hF) ≅
        HomotopyCategory.mk (inverseImageVertex hG)) := by
  have := functorSimplicialSet_quasicategory A Z
  have key {C : SSet.{u + 1}} [C.Quasicategory] {B : C.Subcomplex}
      (hB : ∃ P, B = fullSubcategory C P) (x y : (B : SSet.{u + 1}) _⦋0⦌) :
      Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) ↔
        Nonempty (HomotopyCategory.mk x.1 ≅ HomotopyCategory.mk y.1) := by
    obtain ⟨P, rfl⟩ := hB
    exact ⟨fun ⟨e⟩ ↦ ⟨(mapHomotopyCategory (fullSubcategory C P).ι).mapIso e⟩,
      fun ⟨e⟩ ↦ ⟨(isFullyFaithful_fullSubcategory_ι P).ordinary.some.preimageIso e⟩⟩
  refine Iff.trans ?_ (key (exists_inverseImageFunctors_eq A Z) _ _).symm
  constructor
  · rintro ⟨e⟩
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      ← inverseImageVertex_val hF, ← inverseImageVertex_val hG] at e
    exact ⟨e⟩
  · rintro ⟨e⟩
    exact ⟨by
      rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        ← inverseImageVertex_val hF, ← inverseImageVertex_val hG]
      exact e⟩

/-- Let `p : X ⟶ A` and `q : X ⟶ D` be inverse image functors with arrows `α : 1 ⟶ p(U)` and
`β : 1 ⟶ q(U)`. An inverse image functor `K : A ⟶ D` is a map of pairs from `(p, α)` to `(q, β)` if
the pairs `(p ≫ K, K(α))` and `(q, β)` are equivalent in `sectionPairs U D`. -/
def IsMapOfSectionPairs (hD : IsInfinityTopos.{u, u + 1} D) {p : X ⟶ A}
    (hp : IsInverseImageFunctor p) {o : A _⦋0⦌} (α : Edge o (p.app (op ⦋0⦌) U)) (ho : IsFinal A o)
    {q : X ⟶ D} (hq : IsInverseImageFunctor q) {o' : D _⦋0⦌} (β : Edge o' (q.app (op ⦋0⦌) U))
    (ho' : IsFinal D o') {K : A ⟶ D} (hK : IsInverseImageFunctor K) : Prop :=
  Nonempty (HomotopyCategory.mk (sectionPair hD (hp.comp hK) (α.map K) (hK.isFinal ho)) ≅
    HomotopyCategory.mk (sectionPair hD hq β ho'))

variable (hD : IsInfinityTopos.{u, u + 1} D) {p : X ⟶ A} (hp : IsInverseImageFunctor p) {o : A _⦋0⦌}
  (α : Edge o (p.app (op ⦋0⦌) U)) (ho : IsFinal A o) {q : X ⟶ D} (hq : IsInverseImageFunctor q)
  {o' : D _⦋0⦌} (β : Edge o' (q.app (op ⦋0⦌) U)) (ho' : IsFinal D o')

/-- The functor of a map of pairs from `(p, α)` to `(q, β)` lies under `X` up to equivalence. -/
theorem IsMapOfSectionPairs.areHomotopic {K : A ⟶ D} {hK : IsInverseImageFunctor K}
    (h : IsMapOfSectionPairs hD hp α ho hq β ho' hK) : AreHomotopic (p ≫ K) q := by
  have := hD.quasicategory_ambient
  obtain ⟨e⟩ := h
  refine (areHomotopic_iff_nonempty_iso (hp.comp hK) hq).2 ⟨?_⟩
  have e' := (mapHomotopyCategory (pullback.snd (pointedObjectsTarget D)
    (inverseImageEvaluation U D))).mapIso e
  exact eqToIso (congrArg HomotopyCategory.mk (sectionPair_snd hD _ _ _).symm) ≪≫ e' ≪≫
    eqToIso (congrArg HomotopyCategory.mk (sectionPair_snd hD _ _ _))

/-- **Uniqueness.** If inverse image functors `A ⟶ D` are the pairs of an inverse image functor on
`X` and a section, then maps of pairs from `(p, α)` to `(q, β)` are equivalent functors. -/
theorem IsMapOfSectionPairs.unique [A.Quasicategory]
    (h : categoricalEquivalences (sectionComparison hp α ho D)) {K L : A ⟶ D}
    {hK : IsInverseImageFunctor K} {hL : IsInverseImageFunctor L}
    (h₁ : IsMapOfSectionPairs hD hp α ho hq β ho' hK)
    (h₂ : IsMapOfSectionPairs hD hp α ho hq β ho' hL) : AreHomotopic K L := by
  have := hD.quasicategory_ambient
  have := quasicategory_inverseImageFunctors A D
  have : (sectionPairs U D).Quasicategory := quasicategory_sectionPairs hD U
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  have hE := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    h).isEquivalence_mapHomotopyCategory
  refine (areHomotopic_iff_nonempty_iso hK hL).2 ⟨(mapHomotopyCategory
    (sectionComparison hp α ho D)).preimageIso ?_⟩
  exact eqToIso (congrArg HomotopyCategory.mk
    (sectionComparison_inverseImageVertex hD hp α ho hK)) ≪≫ e₁ ≪≫ e₂.symm ≪≫
      eqToIso (congrArg HomotopyCategory.mk
        (sectionComparison_inverseImageVertex hD hp α ho hL).symm)

/-- A functor on `A` is a map of pairs if this holds strictly after restriction along `t : M ⟶ A`,
where `t` sends the pair `(i, α')` to `(p, α)`. -/
private theorem isMapOfSectionPairs_of_areHomotopic {M : SSet.{u + 1}} {i : X ⟶ M}
    (hi : IsInverseImageFunctor i) {t : M ⟶ A} (ht : IsInverseImageFunctor t) (hit : i ≫ t = p)
    {o₁ : M _⦋0⦌} (α' : Edge o₁ (i.app (op ⦋0⦌) U)) (ho₁ : IsFinal M o₁)
    (htα : t.app (op ⦋1⦌) α'.edge = α.edge) {k : M ⟶ D} (hk : IsInverseImageFunctor k)
    (hik : i ≫ k = q) (hkα : k.app (op ⦋1⦌) α'.edge = β.edge) {K : A ⟶ D}
    (hK : IsInverseImageFunctor K) (h : AreHomotopic (t ≫ K) k) :
    IsMapOfSectionPairs hD hp α ho hq β ho' hK := by
  have := hD.quasicategory_ambient
  obtain ⟨e⟩ := (areHomotopic_iff_nonempty_iso (ht.comp hK) hk).1 h
  have e' := (mapHomotopyCategory (sectionComparison hi α' ho₁ D)).mapIso e
  have h₁ := (sectionComparison_inverseImageVertex hD hi α' ho₁ (ht.comp hK)).trans
    (sectionPair_congr hD _ (hp.comp hK) _ (hK.isFinal ho) (β' := α.map K)
      (by rw [← Category.assoc, hit]) (congrArg (K.app (op ⦋1⦌)) htα))
  have h₂ := (sectionComparison_inverseImageVertex hD hi α' ho₁ hk).trans
    (sectionPair_congr hD _ hq _ ho' (β' := β) hik hkα)
  exact ⟨eqToIso (congrArg HomotopyCategory.mk h₁.symm) ≪≫ e' ≪≫
    eqToIso (congrArg HomotopyCategory.mk h₂)⟩

private theorem areHomotopic_of_homMk_comp {M : SSet.{u + 1}} (hM : IsInfinityTopos.{u, u + 1} M)
    (hA : IsInfinityTopos.{u, u + 1} A) (hD : IsInfinityTopos.{u, u + 1} D) {t : M ⟶ A}
    (ht : IsInverseImageFunctor t) {K : A ⟶ D} (hK : IsInverseImageFunctor K) {k : M ⟶ D}
    (hk : IsInverseImageFunctor k)
    (h : HomotopyCategory.homMk (lTopEdge (X := .of hM) (Y := .of hA) ht) ≫
      HomotopyCategory.homMk (lTopEdge (X := .of hA) (Y := .of hD) hK) =
        HomotopyCategory.homMk (lTopEdge (X := .of hM) (Y := .of hD) hk)) :
    AreHomotopic (t ≫ K) k :=
  areHomotopic_of_homMk_lTopEdge_eq (X := .of hM) (Y := .of hD)
    ((homMk_lTopEdge_comp (X := .of hM) (Y := .of hA) (Z := .of hD) ht hK).symm.trans h)

end Pairs

/-! ### The pushout square -/

section Slice

variable {X Y Z : SSet.{u + 1}}

/-- **[HTT Remark 6.3.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=637), in `LTop`.**
Let `f* : X ⟶ Y` be the inverse image functor of a geometric morphism and let `U` be an object of
`X`. The slice `X_{/U}` has a model `M`, with an equivalence `t : M ⟶ X_{/U}`, for which the square
```
  X ⟶ M ≃ X_{/U}
  ↓     ↓
  Y ⟶ Y_{/f*(U)}
```
commutes strictly, and this square is a pushout square of `LTop`. Here the map `i : X ⟶ M` lies
over `π* : X ⟶ X_{/U}` and the lower map is `ρ*`. The diagonal section `1 ⟶ π*(U)` lifts to an arrow
`α : 1 ⟶ i(U)` of `M`, and the functor `k : M ⟶ Y_{/f*(U)}` sends `α` to the diagonal section
`1 ⟶ ρ*(f*(U))`. -/
theorem exists_isPushoutSquare_slice (f : GeometricMorphism.{u, u + 1} Y X)
    {U : X _⦋0⦌}
    [(simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    [(simplicialOvercategory
      (SSet.const (f.inverseImage.app (op ⦋0⦌) U) : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory]
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (η : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) π.inverseImage)
    (hη : η.IsUnit)
    (ρ : GeometricMorphism.{u, u + 1} (simplicialOvercategory
      (SSet.const (f.inverseImage.app (op ⦋0⦌) U) : (Δ[0] : SSet.{u + 1}) ⟶ Y)) Y)
    (θ : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) ρ.inverseImage)
    (hθ : θ.IsUnit) :
    ∃ (M : SSet.{u + 1}) (hM : IsInfinityTopos.{u, u + 1} M) (i : X ⟶ M)
      (t : M ⟶ simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (k : M ⟶ simplicialOvercategory
        (SSet.const (f.inverseImage.app (op ⦋0⦌) U) : (Δ[0] : SSet.{u + 1}) ⟶ Y))
      (hi : IsInverseImageFunctor i) (hk : IsInverseImageFunctor k)
      (w : f.inverseImage ≫ ρ.inverseImage = i ≫ k) (o : M _⦋0⦌) (α : Edge o (i.app (op ⦋0⦌) U)),
      Mono i ∧ trivialKanFibrations t ∧ i ≫ t = π.inverseImage ∧ IsFinal M o ∧
        t.app (op ⦋1⦌) α.edge = (sliceUnitSection η).edge ∧
        k.app (op ⦋1⦌) α.edge = (sliceUnitSection θ).edge ∧
        IsPushoutSquare (lTopSquare (X := .of π.targetTopos) (Y := .of ρ.targetTopos)
          (M := .of hM) (D := .of ρ.sourceTopos) (.of_geometricMorphism f) hi
          (.of_geometricMorphism ρ) hk w) := by
  have hX := π.targetTopos
  have hY := ρ.targetTopos
  have hA := π.sourceTopos
  have hD := ρ.sourceTopos
  have := hX.quasicategory_ambient
  have := hY.quasicategory_ambient
  have := hA.quasicategory_ambient
  have := hD.quasicategory_ambient
  have ho := isFinal_overcategoryVertex_id U
  have ho₁ := isFinal_overcategoryVertex_id (f.inverseImage.app (op ⦋0⦌) U)
  have hg := IsInverseImageFunctor.of_geometricMorphism f
  have hr := IsInverseImageFunctor.of_geometricMorphism ρ
  have hp := IsInverseImageFunctor.of_geometricMorphism π
  obtain ⟨M, i, t, o', α', hmono, ht, hit, hto, htα, hiso⟩ :=
    exists_sectionModel π.inverseImage (sliceUnitSection η)
  have htl : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp t := by
    rw [SSet.rlp_monomorphisms]
    exact ht
  have : M.Quasicategory :=
    have : InnerFibration t := (innerFibration_iff t).2 fun _ _ a ha ↦ htl a (by
      obtain ⟨_, _, _⟩ := ha
      exact MorphismProperty.monomorphisms.infer_property _)
    quasicategory_of_innerFibration t
  have htc : categoricalEquivalences t := categoricalEquivalence_of_rlp_monomorphisms htl
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations ht
  have hM : IsInfinityTopos.{u, u + 1} M := by
    have hsc : categoricalEquivalences s := categoricalEquivalences.of_postcomp s t htc
      (hs ▸ categoricalEquivalences.id_mem _)
    exact isInfinityTopos_of_categoricalEquivalence hsc hA
  have hti : IsInverseImageFunctor t := (isInverseImageFunctor_iff_isLTopMorphism hM t).2
    (isLTopMorphism_of_categoricalEquivalence htc)
  have hi : IsInverseImageFunctor i := by
    refine (isInverseImageFunctor_iff_isLTopMorphism hX i).2 ?_
    have h : IsLTopMorphism.{u} (i ≫ t) := by
      rw [hit]
      exact (isInverseImageFunctor_iff_isLTopMorphism hX _).1 hp
    exact (isLTopMorphism_comp_iff_of_categoricalEquivalence_right i htc).1 h
  have ho' : IsFinal M o' := (Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations t ht o').2
    (hto.symm ▸ ho)
  have hΦ {W : SSet.{u + 1}} (hW : IsInfinityTopos.{u, u + 1} W) :
      categoricalEquivalences (sectionComparison hi α' ho' W) := by
    have := hW.quasicategory_ambient
    refine categoricalEquivalences.of_precomp (inverseImageRestriction hti W) _
      (categoricalEquivalences_inverseImageRestriction hM hA htc hti) ?_
    have h : inverseImageRestriction hti W ≫ sectionComparison hi α' ho' W =
        sectionComparison hp (sliceUnitSection η) ho W :=
      inverseImageRestriction_comp_sectionComparison hi hti hp hit α' htα ho' ho
    rw [h]
    exact categoricalEquivalences_sectionComparison_slice hX π η hη _ rfl ho hW
  obtain ⟨k, hk, w, hkα⟩ := exists_functor_of_section hD hg hi hr ho' (sliceUnitSection θ) ho₁
    (hΦ hD) (hiso _ hM hi ho')
  have hfib {W : SSet.{u + 1}} (hW : IsInfinityTopos.{u, u + 1} W) :
      Fibration (inverseImageCoreRestriction hi W) := by
    have := hW.quasicategory_ambient
    have := quasicategory_inverseImageFunctors X W
    exact fibration_equivalenceCoreMap_of_quasicategoryIsofibrations _
      (isIsofibration_inverseImageRestriction hM hi)
  refine ⟨M, hM, i, t, k, hi, hk, w, o', α', hmono, ht, hit, ho', htα, hkα, ?_⟩
  refine isPushoutSquare_lTopSquare (X := .of hX) (Y := .of hY) (M := .of hM) (D := .of hD)
    hg hi hr hk w hfib fun {W} hW ↦ ?_
  refine exists_map_pullback_core hg hi hr hk w α' ho' hW (hfib hW) (hΦ hW) ?_
  rw [sectionComparison_congr hr (α := squareSection w α') (β := sliceUnitSection θ)
    ((squareSection_edge w α').trans hkα) (hk.isFinal ho') ho₁]
  exact categoricalEquivalences_sectionComparison_slice hY ρ θ hθ _ rfl ho₁ hW

/-- The functor `X_{/U} ⟶ Y_{/f*(U)}` induced by an inverse image functor `f* : X ⟶ Y`: an inverse
image functor `K` for which the pair of `π* ≫ K` and the image under `K` of the diagonal section
`1 ⟶ π*(U)` is equivalent to the pair of `f* ≫ ρ*` and the diagonal section `1 ⟶ ρ*(f*(U))`. These
pairs are objects of the ∞-category of inverse image functors `φ` on `X` with a section of `φ(U)`.
By HTT Remark 6.3.5.7 this determines `K` up to equivalence (`IsInducedOnSlices.unique`). -/
def IsInducedOnSlices (f : GeometricMorphism.{u, u + 1} Y X)
    {U : X _⦋0⦌} (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (η : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) π.inverseImage)
    (ρ : GeometricMorphism.{u, u + 1} (simplicialOvercategory
      (SSet.const (f.inverseImage.app (op ⦋0⦌) U) : (Δ[0] : SSet.{u + 1}) ⟶ Y)) Y)
    (θ : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) ρ.inverseImage)
    {K : simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
      simplicialOvercategory
        (SSet.const (f.inverseImage.app (op ⦋0⦌) U) : (Δ[0] : SSet.{u + 1}) ⟶ Y)}
    (hK : IsInverseImageFunctor K) : Prop :=
  IsMapOfSectionPairs ρ.sourceTopos (.of_geometricMorphism π) (sliceUnitSection η)
    (@isFinal_overcategoryVertex_id _ π.targetTopos.quasicategory_ambient U)
    ((IsInverseImageFunctor.of_geometricMorphism f).comp (.of_geometricMorphism ρ))
    (sliceUnitSection θ) (@isFinal_overcategoryVertex_id _ ρ.targetTopos.quasicategory_ambient _) hK

/-- The functor induced by `f*` on slices is unique up to equivalence. -/
theorem IsInducedOnSlices.unique {f : GeometricMorphism.{u, u + 1} Y X}
    {U : X _⦋0⦌}
    [(simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    {π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X}
    {η : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) π.inverseImage}
    (hη : η.IsUnit)
    {ρ : GeometricMorphism.{u, u + 1} (simplicialOvercategory
      (SSet.const (f.inverseImage.app (op ⦋0⦌) U) : (Δ[0] : SSet.{u + 1}) ⟶ Y)) Y}
    {θ : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) ρ.inverseImage}
    {K L : simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
      simplicialOvercategory
        (SSet.const (f.inverseImage.app (op ⦋0⦌) U) : (Δ[0] : SSet.{u + 1}) ⟶ Y)}
    {hK : IsInverseImageFunctor K} {hL : IsInverseImageFunctor L}
    (h₁ : IsInducedOnSlices f π η ρ θ hK) (h₂ : IsInducedOnSlices f π η ρ θ hL) :
    AreHomotopic K L := by
  have := π.sourceTopos.quasicategory_ambient
  exact IsMapOfSectionPairs.unique _ _ _ _ _ _ _
    (categoricalEquivalences_sectionComparison_slice π.targetTopos π η hη _ rfl _ ρ.sourceTopos)
      h₁ h₂

/-- **[HTT Remark 6.3.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=637), in `LTop`.**
Let `f* : X ⟶ Y` be the inverse image functor of a geometric morphism, let `U` be an object of `X`,
and let `π* : X ⟶ X_{/U}` and `ρ* : Y ⟶ Y_{/f*(U)}` be right adjoint to the projections. There is a
pushout square of `LTop`
```
  X ⟶ X_{/U}
  ↓     ↓
  Y ⟶ Y_{/f*(U)}
```
with left side `f*`, upper side `π*` and lower side `ρ*`, whose right side is the functor induced by
`f*` in the sense of `IsInducedOnSlices`. -/
theorem exists_isPushoutSquare_lTop_slice (f : GeometricMorphism.{u, u + 1} Y X)
    {U : X _⦋0⦌}
    [(simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    [(simplicialOvercategory
      (SSet.const (f.inverseImage.app (op ⦋0⦌) U) : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory]
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (η : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) π.inverseImage)
    (hη : η.IsUnit)
    (ρ : GeometricMorphism.{u, u + 1} (simplicialOvercategory
      (SSet.const (f.inverseImage.app (op ⦋0⦌) U) : (Δ[0] : SSet.{u + 1}) ⟶ Y)) Y)
    (θ : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) ρ.inverseImage)
    (hθ : θ.IsUnit) :
    ∃ (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (LTop.{u} : SSet.{u + 2}))
      (K : simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
        simplicialOvercategory
          (SSet.const (f.inverseImage.app (op ⦋0⦌) U) : (Δ[0] : SSet.{u + 1}) ⟶ Y))
      (hK : IsInverseImageFunctor K),
      IsInducedOnSlices f π η ρ θ hK ∧ IsPushoutSquare σ ∧ IsSquareWithSides σ
        (lTopEdge (X := .of π.targetTopos) (Y := .of ρ.targetTopos) (.of_geometricMorphism f))
        (lTopEdge (X := .of π.targetTopos) (Y := .of π.sourceTopos) (.of_geometricMorphism π))
        (lTopEdge (X := .of ρ.targetTopos) (Y := .of ρ.sourceTopos) (.of_geometricMorphism ρ))
        (lTopEdge (X := .of π.sourceTopos) (Y := .of ρ.sourceTopos) hK) := by
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have hA := π.sourceTopos
  have := hA.quasicategory_ambient
  have := π.targetTopos.quasicategory_ambient
  obtain ⟨M, hM, i, t, k, hi, hk, w, o', α', -, ht, hit, ho', htα, hkα, hσ⟩ :=
    exists_isPushoutSquare_slice f π η hη ρ θ hθ
  have := IsInfinityTopos.quasicategory_ambient hM
  have htc : categoricalEquivalences t := categoricalEquivalence_of_rlp_monomorphisms (by
    rw [SSet.rlp_monomorphisms]
    exact ht)
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations ht
  have hsc : categoricalEquivalences s := categoricalEquivalences.of_postcomp s t htc
    (hs ▸ categoricalEquivalences.id_mem _)
  have hti : IsInverseImageFunctor t := (isInverseImageFunctor_iff_isLTopMorphism hM t).2
    (isLTopMorphism_of_categoricalEquivalence htc)
  have hsi : IsInverseImageFunctor s := (isInverseImageFunctor_iff_isLTopMorphism hA s).2
    (isLTopMorphism_of_categoricalEquivalence hsc)
  have hr : categoricalEquivalences (inverseImageRestriction hti M) :=
    categoricalEquivalences_inverseImageRestriction hM hA htc hti
  have he := isIso_homMk_lTopEdge (X := .of hM) (Y := .of hA) hti hsi hs hr
  have hcomp : HomotopyCategory.homMk (lTopEdge (X := .of π.targetTopos) (Y := .of hM) hi) ≫
      HomotopyCategory.homMk (lTopEdge (X := .of hM) (Y := .of hA) hti) =
        HomotopyCategory.homMk (lTopEdge (X := .of π.targetTopos) (Y := .of hA)
          (IsInverseImageFunctor.of_geometricMorphism π)) := by
    refine (homMk_lTopEdge_comp (X := .of π.targetTopos) (Y := .of hM) (Z := .of hA)
      hi hti).trans ?_
    congr
  obtain ⟨σ, k', hσ', hsides, hk'⟩ := (isSquareWithSides_lTopSquare (X := .of π.targetTopos)
    (Y := .of ρ.targetTopos) (M := .of hM) (D := .of ρ.sourceTopos) (.of_geometricMorphism f) hi
      (.of_geometricMorphism ρ) hk w).exists_replace_corner he hcomp
  let K := lTopEdgeFunctor k'
  have hK : IsInverseImageFunctor K := isInverseImageFunctor_lTopEdgeFunctor k'
  have hKk : lTopEdge hK = k' := lTopEdge_lTopEdgeFunctor k'
  refine ⟨σ, K, hK, ?_, (isColimitDiagram_iff_of_areHomotopic (hσ'.comp_left _)).1 hσ,
    hKk.symm ▸ hsides⟩
  refine isMapOfSectionPairs_of_areHomotopic _ _ _ _ _ _ _ hi hti hit α' ho' htα hk w.symm hkα hK ?_
  exact areHomotopic_of_homMk_comp hM hA ρ.sourceTopos hti hK hk
    ((congrArg (fun e ↦ _ ≫ HomotopyCategory.homMk e) hKk).trans hk')

end Slice

end

end HigherToposTheory
