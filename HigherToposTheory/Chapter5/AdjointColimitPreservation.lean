module

public import HigherToposTheory.Chapter2.HFinalInvariance
public import HigherToposTheory.Chapter2.OppositeColimitDiagrams
public import HigherToposTheory.Chapter2.SliceCategoricalEquivalences
public import HigherToposTheory.Chapter4.InfinityColimitComparison
public import HigherToposTheory.Chapter5.AdjointColimitLemmas
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-!
# Preservation of colimits and limits by adjoint functors

[HTT Proposition 5.2.3.5, April 9, 2017, printed pp. 349–350](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=367):
if `f : C ⟶ D` is a functor between ∞-categories with a right adjoint `g : D ⟶ C`, then `f`
preserves all colimits which exist in `C`, and `g` preserves all limits which exist in `D`.

## Structure of the proof

1. **Invariance under categorical equivalences.** A categorical equivalence between quasicategories
   preserves and reflects both limit diagrams (`isLimitDiagram_comp_iff_of_categoricalEquivalences`)
   and colimit diagrams (`isColimitDiagram_comp_iff_of_categoricalEquivalences`), via HTT
   Proposition 1.2.9.3 (slice invariance) and Remark 1.2.12.2 (finality invariance).
2. **Left adjoints preserve all colimits.** Given a Cartesian correspondence `q : M ⟶ Δ[1]` with
   categorical equivalences `C ⟶ M₀`, `D ⟶ M₁` and a `q`-coCartesian cylinder `F : C ⊗ Δ[1] ⟶ M`
   from `C ⟶ M₀ ⊆ M` to `f : C ⟶ D ⟶ M₁ ⊆ M`, we follow the printed proof directly:
   - By invariance under categorical equivalences and HTT Lemma 5.2.3.4
     (`IsCartesianFibration.isColimitDiagram_comp_fiberZeroInclusion`), a colimit diagram
     `pBar : K ⋆ Δ[0] ⟶ C` maps to a colimit diagram in `M`.
   - Pulling the restriction maps back along `{1} ⟶ Δ[1]` gives a two-square diagram comparing
     `M_{(pBar ≫ ι₀)/} ×_{Δ[1]} {1} ⟶ M_{(p ≫ ι₀)/} ×_{Δ[1]} {1}` with
     `M_{(pBar ≫ f ≫ ι₁)/} ×_{Δ[1]} {1} ⟶ M_{(p ≫ f ≫ ι₁)/} ×_{Δ[1]} {1}` through the cylinder
     diagrams `PBar = (pBar ▷ Δ[1]) ≫ F` and `P = (p ▷ Δ[1]) ≫ F`.
   - The upper vertical restrictions are trivial Kan fibrations by HTT Lemma 5.2.3.1
     (`trivialKanFibrations_simplicialUndercategory_cocartesianFamily_fiberOne`), and the lower
     vertical restrictions are pullbacks of trivial Kan fibrations because `ι₁ : A ⟶ A ⊗ Δ[1]` is
     right anodyne. By 2-out-of-3 for categorical equivalences, the bottom horizontal map is a
     categorical equivalence.
   - Because `1` is terminal in `Δ[1]`, `(M₁)_{r/} ≅ M_{(r ≫ ι₁)/} ×_{Δ[1]} {1}` strictly
     (`simplicialUndercategoryFiberOneIso`), so `(M₁)_{(pBar ≫ f ≫ target)/} ⟶ (M₁)_{(p ≫ f ≫ target)/}`
     is both a left fibration and a categorical equivalence, hence a trivial Kan fibration. Thus
     `pBar ≫ f ≫ target` is a colimit diagram in `M₁`, and by equivalence invariance `pBar ≫ f` is
     a colimit diagram in `D`.
3. **Opposite duality and right adjoints preserving all limits.** Taking simplicial opposites and
   postcomposing with `(stdSimplex.opIso ⦋1⦌).hom : Δ[1].op ≅ Δ[1]` reverses an adjunction
   `f ⊣ g` to an adjunction `gᵒᵖ ⊣ fᵒᵖ` (`QuasicategoryAdjunction.op`,
   `IsQuasicategoryLeftAdjoint.op`). Applying the colimit-preservation clause to `gᵒᵖ ⊣ fᵒᵖ` and
   translating via `isColimitDiagram_iff_isLimitDiagram_opposite` yields limit preservation for `g`.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
  (opEdgeMap stdSimplex_opIso_inv_naturality oppositeUnderJoinSimplexIso
    rightAnodyneExtensions_cartesianPushoutProduct)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Invariance of limits and colimits under categorical equivalences -/

private theorem isInfinityLimit_congr_diagram {K C : SSet.{u}} {p₁ p₂ : K ⟶ C} (hp : p₁ = p₂)
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) (h₁ : simplicialJoinInr Δ[0] K ≫ f = p₁)
    (h₂ : simplicialJoinInr Δ[0] K ≫ f = p₂) :
    IsInfinityLimit p₁ ((simplicialOvercategoryVertexEquiv p₁).symm ⟨f, h₁⟩) ↔
      IsInfinityLimit p₂ ((simplicialOvercategoryVertexEquiv p₂).symm ⟨f, h₂⟩) := by
  subst hp
  rfl

private theorem simplicialOvercategoryPostcomp_vertex {K C D : SSet.{u}} (q : C ⟶ D)
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    (simplicialOvercategoryPostcomp (simplicialJoinInr Δ[0] K ≫ f) q).app (op ⦋0⦌)
        ((simplicialOvercategoryVertexEquiv (simplicialJoinInr Δ[0] K ≫ f)).symm ⟨f, rfl⟩) =
      (simplicialOvercategoryVertexEquiv ((simplicialJoinInr Δ[0] K ≫ f) ≫ q)).symm
        ⟨f ≫ q, (Category.assoc _ _ _).symm⟩ := by
  let p := simplicialJoinInr Δ[0] K ≫ f
  let c : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩
  apply (simplicialOvercategoryVertexEquiv (p ≫ q)).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_apply_val]
  have hy : SSet.yonedaEquiv.symm ((simplicialOvercategoryPostcomp p q).app (op ⦋0⦌) c) =
      SSet.yonedaEquiv.symm c ≫ simplicialOvercategoryPostcomp p q := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hy, simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryVertexEquiv_apply_val,
    Equiv.apply_symm_apply]

/-- A categorical equivalence between quasicategories preserves and reflects limit diagrams. -/
theorem isLimitDiagram_comp_iff_of_categoricalEquivalences
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {q : C ⟶ D} (hq : SSet.categoricalEquivalences q)
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    IsLimitDiagram (f ≫ q) ↔ IsLimitDiagram f := by
  let p := simplicialJoinInr Δ[0] K ≫ f
  have hq' : SimplicialMap.IsCategoricalEquivalence q :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences q hq
  have hPost : SimplicialMap.IsCategoricalEquivalence (simplicialOvercategoryPostcomp p q) :=
    SimplicialMap.IsCategoricalEquivalence.simplicialOvercategoryPostcomp hq' p
  change IsInfinityLimit (simplicialJoinInr Δ[0] K ≫ (f ≫ q))
      ((simplicialOvercategoryVertexEquiv _).symm ⟨f ≫ q, rfl⟩) ↔ IsLimitDiagram f
  rw [isInfinityLimit_congr_diagram (Category.assoc (simplicialJoinInr Δ[0] K) f q).symm (f ≫ q)
      rfl (Category.assoc _ _ _).symm,
    isInfinityLimit_iff_isHFinal, isLimitDiagram_iff_isHFinal,
    ← simplicialOvercategoryPostcomp_vertex q f]
  exact SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hPost _

/-- A categorical equivalence (in the Book sense) between quasicategories preserves and reflects
limit diagrams. -/
theorem isLimitDiagram_comp_iff_of_isCategoricalEquivalence
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {q : C ⟶ D} (hq : SimplicialMap.IsCategoricalEquivalence q)
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    IsLimitDiagram (f ≫ q) ↔ IsLimitDiagram f :=
  isLimitDiagram_comp_iff_of_categoricalEquivalences hq.categoricalEquivalences f

/-- A categorical equivalence between quasicategories preserves and reflects colimit diagrams. -/
theorem isColimitDiagram_comp_iff_of_categoricalEquivalences
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {q : C ⟶ D} (hq : SSet.categoricalEquivalences q)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram (f ≫ q) ↔ IsColimitDiagram f := by
  have : C.op.Quasicategory := quasicategory_op
  have : D.op.Quasicategory := quasicategory_op
  rw [isColimitDiagram_iff_isLimitDiagram_opposite (f ≫ q),
    isColimitDiagram_iff_isLimitDiagram_opposite f,
    oppositeCoconeDiagram_postcomp]
  exact isLimitDiagram_comp_iff_of_categoricalEquivalences
    ((SSet.categoricalEquivalences_op_iff q).2 hq) (oppositeCoconeDiagram f)

/-- A categorical equivalence (in the Book sense) between quasicategories preserves and reflects
colimit diagrams. -/
theorem isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {q : C ⟶ D} (hq : SimplicialMap.IsCategoricalEquivalence q)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram (f ≫ q) ↔ IsColimitDiagram f :=
  isColimitDiagram_comp_iff_of_categoricalEquivalences hq.categoricalEquivalences f

/-- Precomposing a cone diagram with an isomorphism of diagram shapes preserves and reflects
limit diagrams. -/
private theorem isLimitDiagram_precomp_iso_iff {K K' C : SSet.{u}} (e : K' ≅ K)
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ f) ↔
      IsLimitDiagram f := by
  let p := simplicialJoinInr Δ[0] K ≫ f
  let p' := simplicialJoinInr Δ[0] K' ≫
    (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ f)
  have hp' : e.hom ≫ p = p' := by
    dsimp only [p, p']
    rw [← Category.assoc, ← simplicialJoinInr_naturality, Category.assoc]
  let φ : simplicialOvercategory p ⟶ simplicialOvercategory p' :=
    simplicialOvercategoryRestrict e.hom hp'
  let ψ : simplicialOvercategory p' ⟶ simplicialOvercategory p :=
    simplicialOvercategoryRestrict e.inv (by rw [← hp', Iso.inv_hom_id_assoc])
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    apply (simplicialOvercategoryHomEquiv p _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_restrict, ← Category.id_comp φ,
      simplicialOvercategoryHomEquiv_restrict, ← Category.assoc, ← simplicialJoinBifunctor.map_comp]
    change (simplicialJoinBifunctor.map ((𝟙 _ ≫ 𝟙 _) ×ₘ (e.inv ≫ e.hom)) ≫ _) = _
    rw [Category.id_comp, Iso.inv_hom_id]
    have hid : simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory p) ×ₘ 𝟙 K) = 𝟙 _ := by
      change simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory p, K)) = 𝟙 _
      exact simplicialJoinBifunctor.map_id _
    rw [hid, Category.id_comp]
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply (simplicialOvercategoryHomEquiv p' _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_restrict, ← Category.id_comp ψ,
      simplicialOvercategoryHomEquiv_restrict, ← Category.assoc, ← simplicialJoinBifunctor.map_comp]
    change (simplicialJoinBifunctor.map ((𝟙 _ ≫ 𝟙 _) ×ₘ (e.hom ≫ e.inv)) ≫ _) = _
    rw [Category.id_comp, Iso.hom_inv_id]
    have hid : simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory p') ×ₘ 𝟙 K') = 𝟙 _ := by
      change simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory p', K')) = 𝟙 _
      exact simplicialJoinBifunctor.map_id _
    rw [hid, Category.id_comp]
  let iso : simplicialOvercategory p ≅ simplicialOvercategory p' := ⟨φ, ψ, hφψ, hψφ⟩
  have hv : iso.hom.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) =
      (simplicialOvercategoryVertexEquiv p').symm
        ⟨simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ e.hom) ≫ f, rfl⟩ := by
    apply (simplicialOvercategoryVertexEquiv p').injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val]
    have hy : SSet.yonedaEquiv.symm (iso.hom.app (op ⦋0⦌)
          ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩)) =
        SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) ≫ φ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hy, simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      Equiv.apply_symm_apply]
  change IsInfinityLimit p' _ ↔ IsInfinityLimit p _
  rw [← hv]
  exact ⟨fun h ↦ by
      have h' := LeanFormalizations.Quasicategories.IsFinal.map_iso h iso.symm
      have he := ConcreteCategory.congr_hom (NatTrans.congr_app iso.hom_inv_id (op ⦋0⦌))
        ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩)
      change iso.inv.app (op ⦋0⦌) (iso.hom.app (op ⦋0⦌) _) = _ at he
      rwa [Iso.symm_hom, he] at h',
    fun h ↦ LeanFormalizations.Quasicategories.IsFinal.map_iso h iso⟩

/-! ### Section 2: Strict fiber-1 undercategory isomorphism and left-fibration equivalence -/

private abbrev deltaOneZero : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm 0)

private abbrev deltaOneOne : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm 1)

private theorem hom_stdSimplex_one_ext {X : SSet.{u}} {f g : X ⟶ Δ[1]}
    (h : ∀ x : X _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  let pt : ⦋0⦌ ⟶ ⦋d⦌ := SimplexCategory.const ⦋0⦌ ⦋d⦌ i
  have hf := congrArg (fun x ↦ x 0) (ConcreteCategory.congr_hom (f.naturality pt.op) z)
  have hg := congrArg (fun x ↦ x 0) (ConcreteCategory.congr_hom (g.naturality pt.op) z)
  change (f.app (op ⦋0⦌) (X.map pt.op z)) 0 = (f.app (op ⦋d⦌) z) i at hf
  change (g.app (op ⦋0⦌) (X.map pt.op z)) 0 = (g.app (op ⦋d⦌) z) i at hg
  rw [← hf, ← hg, h]

private theorem simplicialJoin_hom_stdSimplex_one_ext {X Y : SSet.{u}}
    {f g : simplicialJoin X Y ⟶ Δ[1]}
    (hl : simplicialJoinInl X Y ≫ f = simplicialJoinInl X Y ≫ g)
    (hr : simplicialJoinInr X Y ≫ f = simplicialJoinInr X Y ≫ g) : f = g := by
  apply hom_stdSimplex_one_ext
  intro z
  rcases simplicialJoin_vertex_mem_range X Y z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋0⦌)) y

/-- For any map `q : M ⟶ Δ[1]` and diagram `r : A ⟶ M₁` into the strict `1`-fiber `M₁ = q⁻¹{1}`,
postcomposition by the inclusion `ι₁ : M₁ ⟶ M` identifies the undercategory `(M₁)_{r/}` strictly
with the pullback `M_{(r ≫ ι₁)/} ×_{Δ[1]} {1}` over the terminal vertex `1` of `Δ[1]`. -/
def simplicialUndercategoryFiberOneIso {A M : SSet.{u}} (q : M ⟶ Δ[1])
    (r : A ⟶ correspondenceFiber q 1) :
    simplicialUndercategory r ≅
      pullback
        (simplicialUndercategoryProjection
          (r ≫ pullback.fst q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1))) ≫
          q)
        (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1)) := by
  let ι₁ : correspondenceFiber q 1 ⟶ M := pullback.fst q deltaOneOne
  have hι₁q : ι₁ ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [pullback.condition, SSet.comp_const]
  let post : simplicialUndercategory r ⟶ simplicialUndercategory (r ≫ ι₁) :=
    simplicialUndercategoryChange (r := r ≫ ι₁) r (𝟙 A) ι₁ (Category.id_comp _)
  have hpost_proj : post ≫ simplicialUndercategoryProjection (r ≫ ι₁) =
      simplicialUndercategoryProjection r ≫ ι₁ :=
    simplicialUndercategoryChange_projection r (𝟙 A) ι₁ (Category.id_comp _)
  let toPB : simplicialUndercategory r ⟶
      pullback (simplicialUndercategoryProjection (r ≫ ι₁) ≫ q) deltaOneOne :=
    pullback.lift post (stdSimplex.isTerminalObj₀.from _) (by
      rw [← Category.assoc, hpost_proj, Category.assoc, hι₁q, SSet.comp_const, SSet.comp_const])
  let P := pullback (simplicialUndercategoryProjection (r ≫ ι₁) ≫ q) deltaOneOne
  let extM : simplicialJoin A P ⟶ M :=
    (simplicialUndercategoryHomEquiv (r ≫ ι₁) P (pullback.fst _ _)).val
  have hextM_inl : simplicialJoinInl A P ≫ extM = r ≫ ι₁ :=
    (simplicialUndercategoryHomEquiv (r ≫ ι₁) P (pullback.fst _ _)).property
  have hextM_inr : simplicialJoinInr A P ≫ extM =
      pullback.fst _ _ ≫ simplicialUndercategoryProjection (r ≫ ι₁) :=
    (simplicialUndercategoryProjection_homEquiv (r ≫ ι₁) (pullback.fst _ _)).symm
  have hextM_q : extM ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    apply simplicialJoin_hom_stdSimplex_one_ext
    · rw [← Category.assoc, hextM_inl, Category.assoc, hι₁q, SSet.comp_const, SSet.comp_const]
    · rw [← Category.assoc, hextM_inr, Category.assoc, pullback.condition, SSet.comp_const,
        SSet.comp_const]
  let ext1 : simplicialJoin A P ⟶ correspondenceFiber q 1 :=
    pullback.lift extM (stdSimplex.isTerminalObj₀.from _)
      (by rw [hextM_q, SSet.comp_const])
  have hext1_inl : simplicialJoinInl A P ≫ ext1 = r := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hextM_inl]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let fromPB : P ⟶ simplicialUndercategory r :=
    (simplicialUndercategoryHomEquiv r P).symm ⟨ext1, hext1_inl⟩
  refine ⟨toPB, fromPB, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv r (simplicialUndercategory r)).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      have h1 : simplicialJoinBifunctor.map (𝟙 A ×ₘ toPB) ≫ extM =
          (simplicialUndercategoryHomEquiv (r ≫ ι₁) _ (toPB ≫ pullback.fst _ _)).val :=
        (simplicialUndercategoryHomEquiv_naturality (r ≫ ι₁) toPB (pullback.fst _ _)).symm
      rw [h1, pullback.lift_fst]
      have h2 := simplicialUndercategoryHomEquiv_change r (r := r ≫ ι₁) (𝟙 A) ι₁
        (Category.id_comp _) (𝟙 (simplicialUndercategory r))
      rw [Category.id_comp] at h2
      rw [h2]
      have hid : simplicialJoinBifunctor.map (𝟙 A ×ₘ 𝟙 (simplicialUndercategory r)) = 𝟙 _ := by
        change simplicialJoinBifunctor.map (𝟙 (A, simplicialUndercategory r)) = 𝟙 _
        exact simplicialJoinBifunctor.map_id _
      rw [hid, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply (simplicialUndercategoryHomEquiv (r ≫ ι₁) P).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change, Equiv.apply_symm_apply]
      have hid : simplicialJoinBifunctor.map (𝟙 A ×ₘ 𝟙 P) = 𝟙 _ := by
        change simplicialJoinBifunctor.map (𝟙 (A, P)) = 𝟙 _
        exact simplicialJoinBifunctor.map_id _
      rw [hid, Category.id_comp, pullback.lift_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem simplicialUndercategoryFiberOneIso_natural {A B M : SSet.{u}} (q : M ⟶ Δ[1])
    (r : B ⟶ correspondenceFiber q 1) (k : A ⟶ B) :
    simplicialUndercategoryChange (r := k ≫ r) r k (𝟙 _) (by rw [Category.comp_id]) ≫
        (simplicialUndercategoryFiberOneIso q (k ≫ r)).hom =
      (simplicialUndercategoryFiberOneIso q r).hom ≫
        pullback.lift
          (pullback.fst _ _ ≫
            simplicialUndercategoryChange (r := (k ≫ r) ≫ pullback.fst q deltaOneOne)
              (r ≫ pullback.fst q deltaOneOne) k (𝟙 M) (by rw [Category.comp_id, Category.assoc]))
          (pullback.snd _ _)
          (by
            have hp : simplicialUndercategoryChange (r := (k ≫ r) ≫ pullback.fst q deltaOneOne)
                  (r ≫ pullback.fst q deltaOneOne) k (𝟙 M)
                  (by rw [Category.comp_id, Category.assoc]) ≫
                simplicialUndercategoryProjection ((k ≫ r) ≫ pullback.fst q deltaOneOne) =
                simplicialUndercategoryProjection (r ≫ pullback.fst q deltaOneOne) := by
              rw [simplicialUndercategoryChange_projection, Category.comp_id]
            rw [Category.assoc, reassoc_of% hp, pullback.condition]) := by
  let ι₁ := pullback.fst q deltaOneOne
  apply pullback.hom_ext
  · dsimp only [simplicialUndercategoryFiberOneIso]
    rw [Category.assoc (simplicialUndercategoryChange r k (𝟙 _) _), pullback.lift_fst,
      Category.assoc (pullback.lift _ _ _), pullback.lift_fst, pullback.lift_fst_assoc]
    apply (simplicialUndercategoryHomEquiv ((k ≫ r) ≫ ι₁) (simplicialUndercategory r)).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, ← Category.id_comp (simplicialUndercategoryChange r k _ _),
      simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change,
      ← Category.id_comp (simplicialUndercategoryChange r (𝟙 B) _ _),
      simplicialUndercategoryHomEquiv_change]
    have hid : simplicialJoinBifunctor.map (𝟙 A ×ₘ 𝟙 (simplicialUndercategory r)) = 𝟙 _ := by
      change simplicialJoinBifunctor.map (𝟙 (A, simplicialUndercategory r)) = 𝟙 _
      exact simplicialJoinBifunctor.map_id _
    have hidB : simplicialJoinBifunctor.map (𝟙 B ×ₘ 𝟙 (simplicialUndercategory r)) = 𝟙 _ := by
      change simplicialJoinBifunctor.map (𝟙 (B, simplicialUndercategory r)) = 𝟙 _
      exact simplicialJoinBifunctor.map_id _
    rw [hid, hidB, Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id,
      Category.assoc]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem categoricalEquivalences_of_trivialKanFibrations {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) : SSet.categoricalEquivalences f := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf
  exact SSet.categoricalEquivalence_of_rlp_monomorphisms hf

private theorem trivialKanFibrations_of_isLeftFibration_and_categoricalEquivalences
    {X S : SSet.{u}} [S.Quasicategory] {f : X ⟶ S} (hf : IsLeftFibration f)
    (heq : SSet.categoricalEquivalences f) : trivialKanFibrations f := by
  have hqiso : SSet.quasicategoryIsofibrations f := by
    rw [isLeftFibration_iff_leftFibrations] at hf
    rw [SSet.quasicategoryIsofibrations_iff]
    refine ⟨(SSet.innerFibration_iff f).2
      (LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _ hf),
      ⟨fun {a b} sq ↦ ?_⟩⟩
    let : (SSet.coherentIso.{u}).KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
      (fun _ _ j hj ↦ SSet.coherentIso.rlp_terminal_from j
        (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj))
    have hq : LeanFormalizations.Quasicategories.leftFibrations (pullback.snd f b) :=
      LeanFormalizations.Quasicategories.leftFibrations.of_isPullback
        (IsPullback.of_hasPullback f b) hf
    have : HomotopicalAlgebra.Fibration (pullback.snd f b) :=
      LeanFormalizations.Quasicategories.fibration_of_leftFibrations_of_kanComplex _ hq
    have han : SSet.anodyneExtensions SSet.coherentIso.sourceInclusion.{u} :=
      LeanFormalizations.Quasicategories.leftAnodyneExtensions_le_anodyneExtensions _
        LeanFormalizations.Quasicategories.leftAnodyneExtensions_coherentSource
    have sq' : CommSq (pullback.lift a SSet.coherentIso.sourceInclusion sq.w)
        SSet.coherentIso.sourceInclusion (pullback.snd f b) (𝟙 _) := ⟨by simp⟩
    have := han _ (HomotopicalAlgebra.mem_fibrations (pullback.snd f b))
    refine ⟨⟨{ l := sq'.lift ≫ pullback.fst f b, fac_left := ?_, fac_right := ?_ }⟩⟩
    · rw [sq'.fac_left_assoc, pullback.lift_fst]
    · rw [Category.assoc, pullback.condition, sq'.fac_right_assoc, Category.id_comp]
  have hcf : SSet.categoricalFibrations f :=
    (SSet.categoricalFibrations_iff_quasicategoryIsofibrations f).2 hqiso
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← SSet.categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨hcf, heq⟩

private def isInitial_tensor_right {X E : SSet.{u}} (hE : IsInitial E) :
    IsInitial (X ⊗ E) := by
  have hEmpty (d : SimplexCategoryᵒᵖ) : IsEmpty (E.obj d) := ⟨fun e ↦ by
    let iso := hE.uniqueUpToIso (SSet.Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u})))
    exact (iso.hom.app d e).property⟩
  refine IsInitial.ofUniqueHom (fun T ↦ ⟨fun d ↦ TypeCat.ofHom fun p ↦ (hEmpty d).elim p.2, by
    intro d₁ d₂ f; apply ConcreteCategory.hom_ext; intro p; exact (hEmpty d₁).elim p.2⟩)
    (fun T m ↦ by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
      exact (hEmpty d).elim p.2)

private def isInitial_tensor_left {E Y : SSet.{u}} (hE : IsInitial E) :
    IsInitial (E ⊗ Y) :=
  (isInitial_tensor_right (X := Y) hE).ofIso (β_ Y E)

private theorem isRightAnodyne_whiskerLeft {X A B : SSet.{u}} {v : A ⟶ B}
    (hv : IsRightAnodyne v) : IsRightAnodyne (X ◁ v) := by
  rw [isRightAnodyne_iff_rightAnodyneExtensions] at hv ⊢
  let i : ((⊥ : X.Subcomplex) : SSet.{u}) ⟶ X := (⊥ : X.Subcomplex).ι
  have hI₀ : IsInitial (((⊥ : X.Subcomplex) : SSet.{u}) ⊗ A) :=
    isInitial_tensor_left (SSet.Subcomplex.isInitialBot (X := X))
  have hI₁ : IsInitial (((⊥ : X.Subcomplex) : SSet.{u}) ⊗ B) :=
    isInitial_tensor_left (SSet.Subcomplex.isInitialBot (X := X))
  let sq : (curriedTensor SSet.{u}).PushoutObjObj i v :=
    { pt := X ⊗ A
      inl := 𝟙 (X ⊗ A)
      inr := hI₁.to (X ⊗ A)
      isPushout :=
        { w := hI₀.hom_ext _ _
          isColimit' := ⟨PushoutCocone.IsColimit.mk _
            (fun s ↦ s.inl)
            (fun s ↦ Category.id_comp s.inl)
            (fun s ↦ hI₁.hom_ext _ _)
            (fun s m hm _ ↦ (Category.id_comp m).symm.trans hm)⟩ }
      ι := X ◁ v
      inl_ι := Category.id_comp _
      inr_ι := hI₁.hom_ext _ _ }
  exact rightAnodyneExtensions_cartesianPushoutProduct hv sq

private theorem isRightAnodyne_ι₁ (A : SSet.{u}) : IsRightAnodyne (SSet.ι₁ (X := A)) := by
  exact (isRightAnodyne_iff_rightAnodyneExtensions _).2
    (LeanFormalizations.Quasicategories.rightAnodyneExtensions_terminalCylinderEndpoint A)

private theorem trivialKanFibrations_pullback_fiberOne {X Y : SSet.{u}} {pX : X ⟶ Δ[1]}
    {pY : Y ⟶ Δ[1]} {φ : X ⟶ Y} (hφ : φ ≫ pY = pX) (htriv : trivialKanFibrations φ) :
    trivialKanFibrations
      (pullback.lift (pullback.fst pX deltaOneOne ≫ φ) (pullback.snd pX deltaOneOne)
        (by rw [Category.assoc, hφ, pullback.condition]) :
        pullback pX deltaOneOne ⟶ pullback pY deltaOneOne) := by
  let ψ : pullback pX deltaOneOne ⟶ pullback pY deltaOneOne :=
    pullback.lift (pullback.fst pX deltaOneOne ≫ φ) (pullback.snd pX deltaOneOne)
      (by rw [Category.assoc, hφ, pullback.condition])
  have hpb : IsPullback ψ (pullback.fst pX deltaOneOne) (pullback.fst pY deltaOneOne) φ := by
    have outer : IsPullback (ψ ≫ pullback.snd pY deltaOneOne) (pullback.fst pX deltaOneOne)
        deltaOneOne (φ ≫ pY) := by
      simpa only [ψ, pullback.lift_snd, hφ] using (IsPullback.of_hasPullback pX deltaOneOne).flip
    exact outer.of_right (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback pY deltaOneOne).flip
  rw [trivialKanFibrations_iff]
  intro n
  have : HasLiftingProperty (boundary n).ι φ := (trivialKanFibrations_iff _).1 htriv n
  exact hpb.flip.hasLiftingProperty (boundary n).ι

/-! ### Section 3: Left adjoints preserve all colimits (HTT Proposition 5.2.3.5) -/

private theorem intervalFace_zero_eq_ι₀ (A : SSet.{u}) :
    IntervalCorrespondence.intervalFace A 0 = SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalFace, SSet.ι₀]
  · simp [IntervalCorrespondence.intervalFace, SSet.ι₀]

private theorem intervalFace_one_eq_ι₁ (A : SSet.{u}) :
    IntervalCorrespondence.intervalFace A 1 = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalFace, SSet.ι₁]
  · simp [IntervalCorrespondence.intervalFace, SSet.ι₁]

/-- **HTT Proposition 5.2.3.5 (correspondence form, first clause).**
Let `M : IntervalCorrespondence C D` be an interval correspondence between quasicategories whose
projection `M.projection : M.total ⟶ Δ[1]` is a Cartesian fibration, and let `f : C ⟶ D` be a
left-associated functor (`M.IsAssociatedLeft f`). Then `f` preserves all colimits which exist in
`C`. -/
theorem IntervalCorrespondence.IsAssociatedLeft.isColimitDiagram_comp
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {M : IntervalCorrespondence C D} (hCart : IsCartesianFibration M.projection)
    {f : C ⟶ D} (hf : M.IsAssociatedLeft f)
    (pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (hpBar : IsColimitDiagram pBar) :
    IsColimitDiagram (pBar ≫ f) := by
  obtain ⟨F, hF⟩ := hf
  let : InnerFibration M.projection := hCart.innerFibration
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : M.total.Quasicategory := SSet.quasicategory_of_innerFibration M.projection
  let M₀ := correspondenceFiber M.projection 0
  let M₁ := correspondenceFiber M.projection 1
  have : M₀.Quasicategory := by
    have : InnerFibration (pullback.snd M.projection deltaOneZero) :=
      ⟨innerFibrations.pullback_snd M.projection deltaOneZero
        ((innerFibration_iff M.projection).1 hCart.innerFibration)⟩
    exact SSet.quasicategory_of_innerFibration (pullback.snd M.projection deltaOneZero)
  have : M₁.Quasicategory := by
    have : InnerFibration (pullback.snd M.projection deltaOneOne) :=
      ⟨innerFibrations.pullback_snd M.projection deltaOneOne
        ((innerFibration_iff M.projection).1 hCart.innerFibration)⟩
    exact SSet.quasicategory_of_innerFibration (pullback.snd M.projection deltaOneOne)
  have hpBarM₀ : IsColimitDiagram (pBar ≫ M.source) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences M.sourceEquivalence pBar).2 hpBar
  have hpBarM : IsColimitDiagram (pBar ≫ M.sourceInclusion) := by
    have h := hCart.isColimitDiagram_comp_fiberZeroInclusion (pBar ≫ M.source) hpBarM₀
    rwa [Category.assoc] at h
  let p : K ⟶ C := simplicialJoinInl K Δ[0] ≫ pBar
  let PBar : simplicialJoin K (Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ M.total :=
    (pBar ▷ Δ[1]) ≫ F.hom
  let P : K ⊗ (Δ[1] : SSet.{u}) ⟶ M.total := (p ▷ Δ[1]) ≫ F.hom
  have hPBar_ι₀ : SSet.ι₀ ≫ PBar = pBar ≫ M.sourceInclusion := by
    dsimp only [PBar]
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, ← intervalFace_zero_eq_ι₀, F.atSource]
  have hP_ι₀ : SSet.ι₀ ≫ P = p ≫ M.sourceInclusion := by
    dsimp only [P]
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, ← intervalFace_zero_eq_ι₀, F.atSource]
  have hPBar_ι₁ : SSet.ι₁ ≫ PBar = (pBar ≫ f ≫ M.target) ≫ pullback.fst M.projection deltaOneOne := by
    dsimp only [PBar]
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, ← intervalFace_one_eq_ι₁, F.atTarget,
      Category.assoc, Category.assoc]
  have hP_ι₁ : SSet.ι₁ ≫ P = (p ≫ f ≫ M.target) ≫ pullback.fst M.projection deltaOneOne := by
    dsimp only [P]
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, ← intervalFace_one_eq_ι₁, F.atTarget]
    dsimp only [IntervalCorrespondence.targetInclusion]
    simp only [Category.assoc]
  have hP_res : (simplicialJoinInl K Δ[0] ▷ (Δ[1] : SSet.{u})) ≫ PBar = P := by
    dsimp only [PBar, P, p]
    rw [← Category.assoc, ← comp_whiskerRight]
  have hPBar_cocart : ∀ v : (simplicialJoin K (Δ[0] : SSet.{u})) _⦋0⦌,
      IsCocartesianEdge M.projection (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ PBar) := by
    intro v
    have hEq : lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ PBar =
        IntervalCorrespondence.intervalEdge (pBar.app (op ⦋0⦌) v) ≫ F.hom := by
      dsimp only [PBar, IntervalCorrespondence.intervalEdge]
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
          SSet.const_comp]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    rw [hEq]
    exact hF _
  have hP_cocart : ∀ k : K _⦋0⦌,
      IsCocartesianEdge M.projection (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ P) := by
    intro k
    have hEq : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ P =
        IntervalCorrespondence.intervalEdge (p.app (op ⦋0⦌) k) ≫ F.hom := by
      dsimp only [P, IntervalCorrespondence.intervalEdge]
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
          SSet.const_comp]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    rw [hEq]
    exact hF _
  -- Helper lifting any undercategory restriction along `×_{Δ[1]} {1}`
  let liftOne : ∀ {A B : SSet.{u}} (qB : B ⟶ M.total) (k : A ⟶ B) {qA : A ⟶ M.total}
      (hk : k ≫ qB = qA),
      pullback (simplicialUndercategoryProjection qB ≫ M.projection) deltaOneOne ⟶
        pullback (simplicialUndercategoryProjection qA ≫ M.projection) deltaOneOne :=
    fun {A B} qB k {qA} hk ↦
      pullback.lift
        (pullback.fst _ _ ≫ simplicialUndercategoryChange (r := qA) qB k (𝟙 M.total)
          (by rw [Category.comp_id, hk]))
        (pullback.snd _ _)
        (by
          have hp : simplicialUndercategoryChange (r := qA) qB k (𝟙 M.total)
                (by rw [Category.comp_id, hk]) ≫
              simplicialUndercategoryProjection qA = simplicialUndercategoryProjection qB :=
            (simplicialUndercategoryChange_projection (r := qA) qB k (𝟙 M.total)
              (by rw [Category.comp_id, hk])).trans (Category.comp_id _)
          rw [Category.assoc, reassoc_of% hp, pullback.condition])
  have hliftOne_comp : ∀ {A B C' : SSet.{u}} (qC : C' ⟶ M.total) (j : B ⟶ C') (i : A ⟶ B)
      {qB : B ⟶ M.total} (hj : j ≫ qC = qB) {qA : A ⟶ M.total} (hi : i ≫ qB = qA)
      (hij : (i ≫ j) ≫ qC = qA),
      liftOne qC j hj ≫ liftOne qB i hi = liftOne qC (i ≫ j) hij := by
    intro A B C' qC j i qB hj qA hi hij
    apply pullback.hom_ext
    · dsimp only [liftOne]
      rw [Category.assoc (pullback.lift _ _ _), pullback.lift_fst, pullback.lift_fst_assoc,
        pullback.lift_fst, Category.assoc]
      congr 1
      apply (simplicialUndercategoryHomEquiv qA _).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change,
        ← Category.id_comp (simplicialUndercategoryChange (r := qB) qC j (𝟙 M.total) _),
        simplicialUndercategoryHomEquiv_change,
        ← Category.id_comp (simplicialUndercategoryChange (r := qA) qC (i ≫ j) (𝟙 M.total) _),
        simplicialUndercategoryHomEquiv_change, Category.comp_id, Category.comp_id,
        ← Category.assoc, ← simplicialJoinBifunctor.map_comp]
      change simplicialJoinBifunctor.map ((i ≫ j) ×ₘ (𝟙 _ ≫ 𝟙 _)) ≫ _ = _
      rw [Category.comp_id]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  -- Six vertices of the two-square fiber-1 diagram
  let f₀ : pullback (simplicialUndercategoryProjection (pBar ≫ M.sourceInclusion) ≫ M.projection)
        deltaOneOne ⟶
      pullback (simplicialUndercategoryProjection (p ≫ M.sourceInclusion) ≫ M.projection)
        deltaOneOne :=
    liftOne (pBar ≫ M.sourceInclusion) (simplicialJoinInl K Δ[0]) (Category.assoc _ _ _).symm
  let fP : pullback (simplicialUndercategoryProjection PBar ≫ M.projection) deltaOneOne ⟶
      pullback (simplicialUndercategoryProjection P ≫ M.projection) deltaOneOne :=
    liftOne PBar (simplicialJoinInl K Δ[0] ▷ Δ[1]) hP_res
  let f₁ : pullback (simplicialUndercategoryProjection
        ((pBar ≫ f ≫ M.target) ≫ pullback.fst M.projection deltaOneOne) ≫ M.projection)
        deltaOneOne ⟶
      pullback (simplicialUndercategoryProjection
        ((p ≫ f ≫ M.target) ≫ pullback.fst M.projection deltaOneOne) ≫ M.projection)
        deltaOneOne :=
    liftOne ((pBar ≫ f ≫ M.target) ≫ pullback.fst M.projection deltaOneOne)
      (simplicialJoinInl K Δ[0]) (by dsimp only [p]; simp only [Category.assoc])
  let vBar₀ : pullback (simplicialUndercategoryProjection PBar ≫ M.projection) deltaOneOne ⟶
      pullback (simplicialUndercategoryProjection (pBar ≫ M.sourceInclusion) ≫ M.projection)
        deltaOneOne :=
    liftOne PBar SSet.ι₀ hPBar_ι₀
  let v₀ : pullback (simplicialUndercategoryProjection P ≫ M.projection) deltaOneOne ⟶
      pullback (simplicialUndercategoryProjection (p ≫ M.sourceInclusion) ≫ M.projection)
        deltaOneOne :=
    liftOne P SSet.ι₀ hP_ι₀
  let vBar₁ : pullback (simplicialUndercategoryProjection PBar ≫ M.projection) deltaOneOne ⟶
      pullback (simplicialUndercategoryProjection
        ((pBar ≫ f ≫ M.target) ≫ pullback.fst M.projection deltaOneOne) ≫ M.projection)
        deltaOneOne :=
    liftOne PBar SSet.ι₁ hPBar_ι₁
  let v₁ : pullback (simplicialUndercategoryProjection P ≫ M.projection) deltaOneOne ⟶
      pullback (simplicialUndercategoryProjection
        ((p ≫ f ≫ M.target) ≫ pullback.fst M.projection deltaOneOne) ≫ M.projection)
        deltaOneOne :=
    liftOne P SSet.ι₁ hP_ι₁
  have hSq₀ : vBar₀ ≫ f₀ = fP ≫ v₀ := by
    rw [hliftOne_comp PBar SSet.ι₀ (simplicialJoinInl K Δ[0]) hPBar_ι₀ (Category.assoc _ _ _).symm
      (by rw [Category.assoc, hPBar_ι₀, Category.assoc])]
    rw [hliftOne_comp PBar (simplicialJoinInl K Δ[0] ▷ Δ[1]) SSet.ι₀ hP_res hP_ι₀
      (by rw [Category.assoc, hP_res, hP_ι₀])]
    have hι := SSet.ι₀_comp (simplicialJoinInl K (Δ[0] : SSet.{u}))
    have hCongr : ∀ {u₁ u₂ : K ⟶ simplicialJoin K (Δ[0] : SSet.{u}) ⊗ Δ[1]}
        (hu : u₁ = u₂) (h₁ : u₁ ≫ PBar = p ≫ M.sourceInclusion)
        (h₂ : u₂ ≫ PBar = p ≫ M.sourceInclusion),
        liftOne PBar u₁ h₁ = liftOne PBar u₂ h₂ := by
      intro _ _ hu _ _; subst hu; rfl
    exact hCongr hι.symm (by rw [Category.assoc, hPBar_ι₀, Category.assoc])
      (by rw [Category.assoc, hP_res, hP_ι₀])
  have hSq₁ : vBar₁ ≫ f₁ = fP ≫ v₁ := by
    rw [hliftOne_comp PBar SSet.ι₁ (simplicialJoinInl K Δ[0]) hPBar_ι₁
      (by dsimp only [p]; simp only [Category.assoc])
      (by rw [Category.assoc, hPBar_ι₁]; dsimp only [p]; simp only [Category.assoc])]
    rw [hliftOne_comp PBar (simplicialJoinInl K Δ[0] ▷ Δ[1]) SSet.ι₁ hP_res hP_ι₁
      (by rw [Category.assoc, hP_res, hP_ι₁])]
    have hι := SSet.ι₁_comp (simplicialJoinInl K (Δ[0] : SSet.{u}))
    have hCongr : ∀ {u₁ u₂ : K ⟶ simplicialJoin K (Δ[0] : SSet.{u}) ⊗ Δ[1]}
        (hu : u₁ = u₂)
        (h₁ : u₁ ≫ PBar = (p ≫ f ≫ M.target) ≫ pullback.fst M.projection deltaOneOne)
        (h₂ : u₂ ≫ PBar = (p ≫ f ≫ M.target) ≫ pullback.fst M.projection deltaOneOne),
        liftOne PBar u₁ h₁ = liftOne PBar u₂ h₂ := by
      intro _ _ hu _ _; subst hu; rfl
    exact hCongr hι.symm (by rw [Category.assoc, hPBar_ι₁]; dsimp only [p]; simp only [Category.assoc])
      (by rw [Category.assoc, hP_res, hP_ι₁])
  -- Top horizontal arrow `f₀` is a trivial Kan fibration hence a categorical equivalence
  have hf₀_ceq : SSet.categoricalEquivalences f₀ := by
    have htrivM : trivialKanFibrations
        (simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ pBar ≫ M.sourceInclusion)
          (pBar ≫ M.sourceInclusion) (simplicialJoinInl K Δ[0]) (𝟙 M.total) (by simp)) :=
      (isColimitDiagram_iff_trivialKanFibrations_restrict (pBar ≫ M.sourceInclusion)).1 hpBarM
    have htriv : trivialKanFibrations f₀ := by
      have hE : ∀ {qA : K ⟶ M.total} (hk : simplicialJoinInl K Δ[0] ≫ pBar ≫ M.sourceInclusion = qA),
          trivialKanFibrations (liftOne (pBar ≫ M.sourceInclusion) (simplicialJoinInl K Δ[0]) hk) := by
        intro qA hk
        subst hk
        exact trivialKanFibrations_pullback_fiberOne
          (by
            have hp : simplicialUndercategoryChange
                  (r := simplicialJoinInl K Δ[0] ≫ pBar ≫ M.sourceInclusion)
                  (pBar ≫ M.sourceInclusion) (simplicialJoinInl K Δ[0]) (𝟙 M.total) (by simp) ≫
                simplicialUndercategoryProjection
                  (simplicialJoinInl K Δ[0] ≫ pBar ≫ M.sourceInclusion) =
                simplicialUndercategoryProjection (pBar ≫ M.sourceInclusion) :=
              (simplicialUndercategoryChange_projection
                (r := simplicialJoinInl K Δ[0] ≫ pBar ≫ M.sourceInclusion)
                (pBar ≫ M.sourceInclusion) (simplicialJoinInl K Δ[0]) (𝟙 M.total) (by simp)).trans
                (Category.comp_id _)
            exact (reassoc_of% hp) M.projection) htrivM
      exact hE (Category.assoc _ _ _).symm
    exact categoricalEquivalences_of_trivialKanFibrations htriv
  -- Upper vertical arrows `vBar₀`, `v₀` are trivial Kan fibrations by HTT Lemma 5.2.3.1
  have hvBar₀_ceq : SSet.categoricalEquivalences vBar₀ := by
    have h := trivialKanFibrations_simplicialUndercategory_cocartesianFamily_fiberOne
      (q := M.projection) PBar hPBar_cocart
    have hE : ∀ {qA : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ M.total} (hk : SSet.ι₀ ≫ PBar = qA),
        trivialKanFibrations (liftOne PBar SSet.ι₀ hk) := by
      intro qA hk; subst hk; exact h
    exact categoricalEquivalences_of_trivialKanFibrations (hE hPBar_ι₀)
  have hv₀_ceq : SSet.categoricalEquivalences v₀ := by
    have h := trivialKanFibrations_simplicialUndercategory_cocartesianFamily_fiberOne
      (q := M.projection) P hP_cocart
    have hE : ∀ {qA : K ⟶ M.total} (hk : SSet.ι₀ ≫ P = qA),
        trivialKanFibrations (liftOne P SSet.ι₀ hk) := by
      intro qA hk; subst hk; exact h
    exact categoricalEquivalences_of_trivialKanFibrations (hE hP_ι₀)
  -- Lower vertical arrows `vBar₁`, `v₁` are pullbacks of right-anodyne restrictions
  have hvBar₁_ceq : SSet.categoricalEquivalences vBar₁ := by
    have htriv : trivialKanFibrations vBar₁ := by
      have hE : ∀ {qA : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ M.total} (hk : SSet.ι₁ ≫ PBar = qA),
          trivialKanFibrations (liftOne PBar SSet.ι₁ hk) := by
        intro qA hk; subst hk
        exact trivialKanFibrations_pullback_fiberOne
          (by
            have hp : simplicialUndercategoryChange (r := SSet.ι₁ ≫ PBar)
                  PBar SSet.ι₁ (𝟙 M.total) (by simp) ≫
                simplicialUndercategoryProjection (SSet.ι₁ ≫ PBar) =
                simplicialUndercategoryProjection PBar :=
              (simplicialUndercategoryChange_projection (r := SSet.ι₁ ≫ PBar)
                PBar SSet.ι₁ (𝟙 M.total) (by simp)).trans (Category.comp_id _)
            exact (reassoc_of% hp) M.projection)
          (trivialKanFibrations_simplicialUndercategoryRestrict SSet.ι₁ (isRightAnodyne_ι₁ _) PBar)
      exact hE hPBar_ι₁
    exact categoricalEquivalences_of_trivialKanFibrations htriv
  have hv₁_ceq : SSet.categoricalEquivalences v₁ := by
    have htriv : trivialKanFibrations v₁ := by
      have hE : ∀ {qA : K ⟶ M.total} (hk : SSet.ι₁ ≫ P = qA),
          trivialKanFibrations (liftOne P SSet.ι₁ hk) := by
        intro qA hk; subst hk
        exact trivialKanFibrations_pullback_fiberOne
          (by
            have hp : simplicialUndercategoryChange (r := SSet.ι₁ ≫ P)
                  P SSet.ι₁ (𝟙 M.total) (by simp) ≫
                simplicialUndercategoryProjection (SSet.ι₁ ≫ P) =
                simplicialUndercategoryProjection P :=
              (simplicialUndercategoryChange_projection (r := SSet.ι₁ ≫ P)
                P SSet.ι₁ (𝟙 M.total) (by simp)).trans (Category.comp_id _)
            exact (reassoc_of% hp) M.projection)
          (trivialKanFibrations_simplicialUndercategoryRestrict SSet.ι₁ (isRightAnodyne_ι₁ _) P)
      exact hE hP_ι₁
    exact categoricalEquivalences_of_trivialKanFibrations htriv
  -- 2-out-of-3 across the two squares gives `categoricalEquivalences f₁`
  have hfP_ceq : SSet.categoricalEquivalences fP := by
    have hcomp : SSet.categoricalEquivalences (fP ≫ v₀) := by
      rw [← hSq₀]
      exact SSet.categoricalEquivalences.comp_mem _ _ hvBar₀_ceq hf₀_ceq
    exact SSet.categoricalEquivalences.of_postcomp fP v₀ hv₀_ceq hcomp
  have hf₁_ceq : SSet.categoricalEquivalences f₁ := by
    have hcomp : SSet.categoricalEquivalences (vBar₁ ≫ f₁) := by
      rw [hSq₁]
      exact SSet.categoricalEquivalences.comp_mem _ _ hfP_ceq hv₁_ceq
    exact SSet.categoricalEquivalences.of_precomp vBar₁ f₁ hvBar₁_ceq hcomp
  -- Transfer via the strict isomorphism `simplicialUndercategoryFiberOneIso` to `M₁`
  let φ₁ : simplicialUndercategory (pBar ≫ f ≫ M.target) ⟶
      simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ pBar ≫ f ≫ M.target) :=
    simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ pBar ≫ f ≫ M.target)
      (pBar ≫ f ≫ M.target) (simplicialJoinInl K Δ[0]) (𝟙 M₁) (by rw [Category.comp_id])
  have hφ₁_ceq : SSet.categoricalEquivalences φ₁ := by
    have hNat := simplicialUndercategoryFiberOneIso_natural M.projection
      (pBar ≫ f ≫ M.target) (simplicialJoinInl K Δ[0])
    have heq_p : (simplicialJoinInl K Δ[0] ≫ pBar ≫ f ≫ M.target) ≫
          pullback.fst M.projection deltaOneOne =
        (p ≫ f ≫ M.target) ≫ pullback.fst M.projection deltaOneOne := by
      dsimp only [p]
      simp only [Category.assoc]
    let eBot : pullback (simplicialUndercategoryProjection
          ((simplicialJoinInl K Δ[0] ≫ pBar ≫ f ≫ M.target) ≫
            pullback.fst M.projection deltaOneOne) ≫ M.projection) deltaOneOne ≅
        pullback (simplicialUndercategoryProjection
          ((p ≫ f ≫ M.target) ≫ pullback.fst M.projection deltaOneOne) ≫ M.projection)
          deltaOneOne :=
      eqToIso (congrArg (fun r ↦ pullback (simplicialUndercategoryProjection r ≫ M.projection)
        deltaOneOne) heq_p)
    have hcomm : φ₁ ≫ (simplicialUndercategoryFiberOneIso M.projection
          (simplicialJoinInl K Δ[0] ≫ pBar ≫ f ≫ M.target)).hom ≫ eBot.hom =
        (simplicialUndercategoryFiberOneIso M.projection (pBar ≫ f ≫ M.target)).hom ≫ f₁ := by
      rw [← Category.assoc φ₁, hNat,
        Category.assoc (simplicialUndercategoryFiberOneIso M.projection (pBar ≫ f ≫ M.target)).hom]
      congr 1
    have hRHS : SSet.categoricalEquivalences
        ((simplicialUndercategoryFiberOneIso M.projection (pBar ≫ f ≫ M.target)).hom ≫ f₁) :=
      SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _) hf₁_ceq
    rw [← hcomm] at hRHS
    have hIsoRight : SSet.categoricalEquivalences
        ((simplicialUndercategoryFiberOneIso M.projection
          (simplicialJoinInl K Δ[0] ≫ pBar ≫ f ≫ M.target)).hom ≫ eBot.hom) :=
      SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _) (SSet.categoricalEquivalences.of_isIso _)
    exact SSet.categoricalEquivalences.of_postcomp φ₁ _ hIsoRight hRHS
  have hpBar_fM₁ : IsColimitDiagram (pBar ≫ f ≫ M.target) := by
    rw [isColimitDiagram_iff_trivialKanFibrations_restrict]
    have : Mono (simplicialJoinInl K (Δ[0] : SSet.{u})) := by
      let E : SSet.{u} := (⊥ : Subcomplex (Δ[0] : SSet.{u}))
      have hE : IsInitial E := SSet.Subcomplex.isInitialBot
      have : Mono (simplicialJoinBifunctor.map (𝟙 K ×ₘ (⊥ : Subcomplex (Δ[0] : SSet.{u})).ι)) :=
        simplicialJoin_map_mono (𝟙 K) (⊥ : Subcomplex (Δ[0] : SSet.{u})).ι
      have hEq : simplicialJoinInl K (Δ[0] : SSet.{u}) =
          (simplicialJoinRightUnitIso (K := K) hE).hom ≫
            simplicialJoinBifunctor.map (𝟙 K ×ₘ (⊥ : Subcomplex (Δ[0] : SSet.{u})).ι) := by
        change simplicialJoinInl K (Δ[0] : SSet.{u}) =
          simplicialJoinInl K E ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ (⊥ : Subcomplex (Δ[0] : SSet.{u})).ι)
        rw [simplicialJoinInl_naturality, Category.id_comp]
      rw [hEq]
      exact mono_comp _ _
    have hLeft : IsLeftFibration φ₁ :=
      isLeftFibration_simplicialUndercategoryRestrict (simplicialJoinInl K Δ[0])
        (pBar ≫ f ≫ M.target)
    have : (simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ pBar ≫ f ≫ M.target)).Quasicategory :=
      quasicategory_simplicialUndercategory _
    exact trivialKanFibrations_of_isLeftFibration_and_categoricalEquivalences hLeft hφ₁_ceq
  rw [← Category.assoc] at hpBar_fM₁
  exact (isColimitDiagram_comp_iff_of_categoricalEquivalences M.targetEquivalence (pBar ≫ f)).1
    hpBar_fM₁

/-- **HTT Proposition 5.2.3.5 (first clause)**
([April 9, 2017, printed p. 349](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=367)).
If `f : C ⟶ D` is a functor between ∞-categories which admits a right adjoint `g : D ⟶ C`, then
`f` preserves all colimits which exist in `C`. -/
theorem IsQuasicategoryLeftAdjoint.isColimitDiagram_comp
    {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint f g)
    (pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (hpBar : IsColimitDiagram pBar) :
    IsColimitDiagram (pBar ≫ f) := by
  obtain ⟨M, hf, _⟩ := hAdj
  let : C.Quasicategory := M.sourceQuasicategory
  let : D.Quasicategory := M.targetQuasicategory
  exact hf.isColimitDiagram_comp M.cartesian pBar hpBar

/-! ### Section 4: Opposite duality of adjunctions and limit preservation -/

private theorem op_deltaOneZero_comp_opIso :
    opFunctor.map deltaOneZero.{u} ≫ (stdSimplex.opIso.{u} ⦋1⦌).hom =
      (stdSimplex.opIso.{u} ⦋0⦌).hom ≫ deltaOneOne.{u} := by
  have h0 : deltaOneZero.{u} = stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
  have h1 : deltaOneOne.{u} = stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
  rw [h0, h1]
  have hnat := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ (0 : Fin 2))
  have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
      SimplexCategory.δ (1 : Fin 2) := by decide
  rw [hrev] at hnat
  rw [← Iso.eq_comp_inv, Category.assoc, hnat, Iso.hom_inv_id_assoc]

private theorem op_deltaOneOne_comp_opIso :
    opFunctor.map deltaOneOne.{u} ≫ (stdSimplex.opIso.{u} ⦋1⦌).hom =
      (stdSimplex.opIso.{u} ⦋0⦌).hom ≫ deltaOneZero.{u} := by
  have h0 : deltaOneZero.{u} = stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
  have h1 : deltaOneOne.{u} = stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
  rw [h0, h1]
  have hnat := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ (1 : Fin 2))
  have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
      SimplexCategory.δ (0 : Fin 2) := by decide
  rw [hrev] at hnat
  rw [← Iso.eq_comp_inv, Category.assoc, hnat, Iso.hom_inv_id_assoc]

/-- The strict `1`-fiber of `q : X ⟶ Δ[1]`, read oppositely, is isomorphic to the strict `0`-fiber
of `qᵒᵖ ≫ (stdSimplex.opIso ⦋1⦌).hom : X.op ⟶ Δ[1]`. -/
private def opCorrespondenceFiberOneIso {X : SSet.{u}} (q : X ⟶ Δ[1]) :
    (correspondenceFiber q 1).op ≅
      correspondenceFiber (opFunctor.map q ≫ (stdSimplex.opIso.{u} ⦋1⦌).hom) 0 := by
  let : opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have pbOp : IsPullback (opFunctor.map (pullback.fst q deltaOneOne))
      (opFunctor.map (pullback.snd q deltaOneOne)) (opFunctor.map q)
      (opFunctor.map deltaOneOne.{u}) :=
    (IsPullback.of_hasPullback q deltaOneOne).map opFunctor
  have pbShift : IsPullback (opFunctor.map (pullback.fst q deltaOneOne))
      (opFunctor.map (pullback.snd q deltaOneOne) ≫ (stdSimplex.opIso.{u} ⦋0⦌).hom)
      (opFunctor.map q ≫ (stdSimplex.opIso.{u} ⦋1⦌).hom) deltaOneZero.{u} := by
    refine IsPullback.of_iso pbOp (Iso.refl _) (Iso.refl _) (stdSimplex.opIso.{u} ⦋0⦌)
      (stdSimplex.opIso.{u} ⦋1⦌) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · exact op_deltaOneOne_comp_opIso
  exact pbShift.isoPullback

/-- The strict `0`-fiber of `q : X ⟶ Δ[1]`, read oppositely, is isomorphic to the strict `1`-fiber
of `qᵒᵖ ≫ (stdSimplex.opIso ⦋1⦌).hom : X.op ⟶ Δ[1]`. -/
private def opCorrespondenceFiberZeroIso {X : SSet.{u}} (q : X ⟶ Δ[1]) :
    (correspondenceFiber q 0).op ≅
      correspondenceFiber (opFunctor.map q ≫ (stdSimplex.opIso.{u} ⦋1⦌).hom) 1 := by
  let : opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have pbOp : IsPullback (opFunctor.map (pullback.fst q deltaOneZero))
      (opFunctor.map (pullback.snd q deltaOneZero)) (opFunctor.map q)
      (opFunctor.map deltaOneZero.{u}) :=
    (IsPullback.of_hasPullback q deltaOneZero).map opFunctor
  have pbShift : IsPullback (opFunctor.map (pullback.fst q deltaOneZero))
      (opFunctor.map (pullback.snd q deltaOneZero) ≫ (stdSimplex.opIso.{u} ⦋0⦌).hom)
      (opFunctor.map q ≫ (stdSimplex.opIso.{u} ⦋1⦌).hom) deltaOneOne.{u} := by
    refine IsPullback.of_iso pbOp (Iso.refl _) (Iso.refl _) (stdSimplex.opIso.{u} ⦋0⦌)
      (stdSimplex.opIso.{u} ⦋1⦌) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · exact op_deltaOneZero_comp_opIso
  exact pbShift.isoPullback

/-- The opposite of an interval correspondence `M` from `C` to `D` is an interval correspondence
`M.op` from `D.op` to `C.op`, obtained by taking simplicial opposites and reindexing the base
`Δ[1].op ≅ Δ[1]`. -/
def IntervalCorrespondence.op {C D : SSet.{u}} (M : IntervalCorrespondence C D) :
    IntervalCorrespondence D.op C.op where
  total := M.total.op
  projection := opFunctor.map M.projection ≫ (stdSimplex.opIso.{u} ⦋1⦌).hom
  source := opFunctor.map M.target ≫ (opCorrespondenceFiberOneIso M.projection).hom
  target := opFunctor.map M.source ≫ (opCorrespondenceFiberZeroIso M.projection).hom
  sourceEquivalence :=
    SSet.categoricalEquivalences.comp_mem _ _
      ((SSet.categoricalEquivalences_op_iff M.target).2 M.targetEquivalence)
      (SSet.categoricalEquivalences.of_isIso _)
  targetEquivalence :=
    SSet.categoricalEquivalences.comp_mem _ _
      ((SSet.categoricalEquivalences_op_iff M.source).2 M.sourceEquivalence)
      (SSet.categoricalEquivalences.of_isIso _)

private theorem IntervalCorrespondence.op_sourceInclusion {C D : SSet.{u}}
    (M : IntervalCorrespondence C D) :
    M.op.sourceInclusion = opFunctor.map M.targetInclusion := by
  dsimp only [IntervalCorrespondence.op, IntervalCorrespondence.sourceInclusion,
    IntervalCorrespondence.targetInclusion, opCorrespondenceFiberOneIso]
  rw [Category.assoc, IsPullback.isoPullback_hom_fst, ← opFunctor.map_comp]

private theorem IntervalCorrespondence.op_targetInclusion {C D : SSet.{u}}
    (M : IntervalCorrespondence C D) :
    M.op.targetInclusion = opFunctor.map M.sourceInclusion := by
  dsimp only [IntervalCorrespondence.op, IntervalCorrespondence.targetInclusion,
    IntervalCorrespondence.sourceInclusion, opCorrespondenceFiberZeroIso]
  rw [Category.assoc, IsPullback.isoPullback_hom_fst, ← opFunctor.map_comp]

/-- Canonical product isomorphism `(A ⊗ B).op ≅ A.op ⊗ B.op` for simplicial sets. -/
private def opProdIso (A B : SSet.{u}) : (A ⊗ B).op ≅ A.op ⊗ B.op where
  hom := lift (opFunctor.map (fst A B)) (opFunctor.map (snd A B))
  inv :=
    { app := fun _ ↦ TypeCat.ofHom id
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  inv_hom_id := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl

private theorem opProdIso_hom_fst (A B : SSet.{u}) :
    (opProdIso A B).hom ≫ fst A.op B.op = opFunctor.map (fst A B) :=
  CartesianMonoidalCategory.lift_fst _ _

private theorem opProdIso_hom_snd (A B : SSet.{u}) :
    (opProdIso A B).hom ≫ snd A.op B.op = opFunctor.map (snd A B) :=
  CartesianMonoidalCategory.lift_snd _ _

@[reassoc]
private theorem opProdIso_inv_op_snd (A B : SSet.{u}) :
    (opProdIso A B).inv ≫ opFunctor.map (snd A B) = snd A.op B.op := by
  rw [← opProdIso_hom_snd, Iso.inv_hom_id_assoc]

private theorem op_const_eq {A B : SSet.{u}} (b : B _⦋0⦌) :
    opFunctor.map (SSet.const b : A ⟶ B) = SSet.const (opObjEquiv.symm b) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem intervalFace_zero_opProd (D : SSet.{u}) :
    IntervalCorrespondence.intervalFace D.op 0 ≫
        (D.op ◁ (stdSimplex.opIso.{u} ⦋1⦌).inv) ≫ (opProdIso D Δ[1]).inv =
      opFunctor.map (IntervalCorrespondence.intervalFace D 1) := by
  rw [← Category.assoc, Iso.comp_inv_eq]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, opProdIso_hom_fst,
      ← opFunctor.map_comp, CartesianMonoidalCategory.lift_fst, opFunctor.map_id,
      CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst]
  · rw [Category.assoc, Category.assoc, opProdIso_hom_snd,
      ← opFunctor.map_comp, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.lift_snd_assoc]
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : D.op ⟶ Δ[1]) =
        stdSimplex.isTerminalObj₀.from D.op ≫ deltaOneZero.{u} := by
      rw [SSet.comp_const]
    have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : D ⟶ Δ[1]) =
        stdSimplex.isTerminalObj₀.from D ≫ deltaOneOne.{u} := by
      rw [SSet.comp_const]
    rw [h0, h1, opFunctor.map_comp, Category.assoc,
      show deltaOneZero.{u} ≫ (stdSimplex.opIso.{u} ⦋1⦌).inv =
          (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map deltaOneOne.{u} by
        rw [Iso.comp_inv_eq, Category.assoc, op_deltaOneOne_comp_opIso, Iso.inv_hom_id_assoc],
      ← Category.assoc]
    congr 1

private theorem intervalFace_one_opProd (D : SSet.{u}) :
    IntervalCorrespondence.intervalFace D.op 1 ≫
        (D.op ◁ (stdSimplex.opIso.{u} ⦋1⦌).inv) ≫ (opProdIso D Δ[1]).inv =
      opFunctor.map (IntervalCorrespondence.intervalFace D 0) := by
  rw [← Category.assoc, Iso.comp_inv_eq]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, opProdIso_hom_fst,
      ← opFunctor.map_comp, CartesianMonoidalCategory.lift_fst, opFunctor.map_id,
      CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst]
  · rw [Category.assoc, Category.assoc, opProdIso_hom_snd,
      ← opFunctor.map_comp, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.lift_snd_assoc]
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : D ⟶ Δ[1]) =
        stdSimplex.isTerminalObj₀.from D ≫ deltaOneZero.{u} := by
      rw [SSet.comp_const]
    have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : D.op ⟶ Δ[1]) =
        stdSimplex.isTerminalObj₀.from D.op ≫ deltaOneOne.{u} := by
      rw [SSet.comp_const]
    rw [h0, h1, opFunctor.map_comp, Category.assoc,
      show deltaOneOne.{u} ≫ (stdSimplex.opIso.{u} ⦋1⦌).inv =
          (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map deltaOneZero.{u} by
        rw [Iso.comp_inv_eq, Category.assoc, op_deltaOneZero_comp_opIso, Iso.inv_hom_id_assoc],
      ← Category.assoc]
    congr 1

private theorem intervalEdge_opProd {D : SSet.{u}} (y' : D.op _⦋0⦌) :
    IntervalCorrespondence.intervalEdge y' ≫
        (D.op ◁ (stdSimplex.opIso.{u} ⦋1⦌).inv) ≫ (opProdIso D Δ[1]).inv =
      (stdSimplex.opIso.{u} ⦋1⦌).inv ≫
        opFunctor.map (IntervalCorrespondence.intervalEdge (opObjEquiv y')) := by
  rw [← Category.assoc, Iso.comp_inv_eq]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, opProdIso_hom_fst,
      Category.assoc (stdSimplex.opIso.{u} ⦋1⦌).inv,
      ← opFunctor.map_comp, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst,
      op_const_eq, Equiv.symm_apply_apply, SSet.comp_const]
  · rw [Category.assoc, Category.assoc, opProdIso_hom_snd,
      Category.assoc (stdSimplex.opIso.{u} ⦋1⦌).inv,
      ← opFunctor.map_comp, CartesianMonoidalCategory.lift_snd, opFunctor.map_id,
      Category.comp_id, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]

private theorem isCocartesianEdge_comp_iso {X S T : SSet.{u}} {p : X ⟶ S} (e : S ≅ T)
    {u : (Δ[1] : SSet.{u}) ⟶ X} (hu : IsCocartesianEdge p u) :
    IsCocartesianEdge (p ≫ e.hom) u := by
  rw [isCocartesianEdge_iff_hasLift_firstOuterHorn] at hu ⊢
  intro n d c sq hinit
  have sq' : CommSq d (horn (0 + n + 2) 0).ι p (c ≫ e.inv) :=
    ⟨by rw [← Category.assoc, ← sq.w, Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id]⟩
  obtain ⟨⟨l⟩⟩ := hu n sq' hinit
  refine ⟨⟨{ l := l.l, fac_left := l.fac_left, fac_right := ?_ }⟩⟩
  rw [← Category.assoc, l.fac_right, Category.assoc, e.inv_hom_id, Category.comp_id]

private theorem isCartesianEdge_comp_iso {X S T : SSet.{u}} {p : X ⟶ S} (e : S ≅ T)
    {u : (Δ[1] : SSet.{u}) ⟶ X} (hu : IsCartesianEdge p u) :
    IsCartesianEdge (p ≫ e.hom) u := by
  rw [isCartesianEdge_iff_isCocartesianEdge_op] at hu ⊢
  rw [opFunctor.map_comp]
  exact isCocartesianEdge_comp_iso (opFunctor.mapIso e) hu

/-- A right-associated functor `g : D ⟶ C` for `M` becomes a left-associated functor
`gᵒᵖ : D.op ⟶ C.op` for `M.op`. -/
theorem IntervalCorrespondence.IsAssociatedRight.op_isAssociatedLeft
    {C D : SSet.{u}} {M : IntervalCorrespondence C D} {g : D ⟶ C}
    (hg : M.IsAssociatedRight g) :
    M.op.IsAssociatedLeft (opFunctor.map g) := by
  obtain ⟨G, hG⟩ := hg
  let Fhom : D.op ⊗ (Δ[1] : SSet.{u}) ⟶ M.total.op :=
    (D.op ◁ (stdSimplex.opIso.{u} ⦋1⦌).inv) ≫ (opProdIso D Δ[1]).inv ≫ opFunctor.map G.hom
  let F : M.op.Cylinder M.op.sourceInclusion (opFunctor.map g ≫ M.op.targetInclusion) :=
    { hom := Fhom
      over := by
        dsimp only [Fhom, IntervalCorrespondence.op]
        rw [Category.assoc, Category.assoc, ← opFunctor.map_comp_assoc, G.over,
          opProdIso_inv_op_snd_assoc, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
          Iso.inv_hom_id, Category.comp_id]
      atSource := by
        rw [M.op_sourceInclusion]
        change IntervalCorrespondence.intervalFace D.op 0 ≫ Fhom = opFunctor.map M.targetInclusion
        dsimp only [Fhom]
        calc
          IntervalCorrespondence.intervalFace D.op 0 ≫
              (D.op ◁ (stdSimplex.opIso.{u} ⦋1⦌).inv) ≫ (opProdIso D Δ[1]).inv ≫
              opFunctor.map G.hom
              = (IntervalCorrespondence.intervalFace D.op 0 ≫
                  (D.op ◁ (stdSimplex.opIso.{u} ⦋1⦌).inv) ≫ (opProdIso D Δ[1]).inv) ≫
                  opFunctor.map G.hom := by simp only [Category.assoc]
          _ = opFunctor.map (IntervalCorrespondence.intervalFace D 1) ≫ opFunctor.map G.hom := by
                rw [intervalFace_zero_opProd]
          _ = opFunctor.map (IntervalCorrespondence.intervalFace D 1 ≫ G.hom) :=
                (opFunctor.map_comp _ _).symm
          _ = opFunctor.map M.targetInclusion := by rw [G.atTarget]
      atTarget := by
        rw [M.op_targetInclusion]
        change IntervalCorrespondence.intervalFace D.op 1 ≫ Fhom =
          opFunctor.map g ≫ opFunctor.map M.sourceInclusion
        rw [← opFunctor.map_comp]
        dsimp only [Fhom]
        calc
          IntervalCorrespondence.intervalFace D.op 1 ≫
              (D.op ◁ (stdSimplex.opIso.{u} ⦋1⦌).inv) ≫ (opProdIso D Δ[1]).inv ≫
              opFunctor.map G.hom
              = (IntervalCorrespondence.intervalFace D.op 1 ≫
                  (D.op ◁ (stdSimplex.opIso.{u} ⦋1⦌).inv) ≫ (opProdIso D Δ[1]).inv) ≫
                  opFunctor.map G.hom := by simp only [Category.assoc]
          _ = opFunctor.map (IntervalCorrespondence.intervalFace D 0) ≫ opFunctor.map G.hom := by
                rw [intervalFace_one_opProd]
          _ = opFunctor.map (IntervalCorrespondence.intervalFace D 0 ≫ G.hom) :=
                (opFunctor.map_comp _ _).symm
          _ = opFunctor.map (g ≫ M.sourceInclusion) := by rw [G.atSource] }
  refine ⟨F, fun y' ↦ ?_⟩
  have hEdge : IntervalCorrespondence.intervalEdge y' ≫ F.hom =
      opEdgeMap (IntervalCorrespondence.intervalEdge (opObjEquiv y') ≫ G.hom) := by
    change IntervalCorrespondence.intervalEdge y' ≫ Fhom = _
    dsimp only [Fhom]
    calc
      IntervalCorrespondence.intervalEdge y' ≫
          (D.op ◁ (stdSimplex.opIso.{u} ⦋1⦌).inv) ≫ (opProdIso D Δ[1]).inv ≫
          opFunctor.map G.hom
          = (IntervalCorrespondence.intervalEdge y' ≫
              (D.op ◁ (stdSimplex.opIso.{u} ⦋1⦌).inv) ≫ (opProdIso D Δ[1]).inv) ≫
              opFunctor.map G.hom := by simp only [Category.assoc]
      _ = ((stdSimplex.opIso.{u} ⦋1⦌).inv ≫
            opFunctor.map (IntervalCorrespondence.intervalEdge (opObjEquiv y'))) ≫
            opFunctor.map G.hom := by rw [intervalEdge_opProd]
      _ = opEdgeMap (IntervalCorrespondence.intervalEdge (opObjEquiv y') ≫ G.hom) := by
            dsimp only [opEdgeMap]
            rw [Category.assoc, ← opFunctor.map_comp]
  rw [hEdge]
  exact isCocartesianEdge_comp_iso (stdSimplex.opIso.{u} ⦋1⦌)
    ((isCartesianEdge_iff_isCocartesianEdge_op M.projection _).1 (hG (opObjEquiv y')))

/-- A left-associated functor `f : C ⟶ D` for `M` becomes a right-associated functor
`fᵒᵖ : C.op ⟶ D.op` for `M.op`. -/
theorem IntervalCorrespondence.IsAssociatedLeft.op_isAssociatedRight
    {C D : SSet.{u}} {M : IntervalCorrespondence C D} {f : C ⟶ D}
    (hf : M.IsAssociatedLeft f) :
    M.op.IsAssociatedRight (opFunctor.map f) := by
  obtain ⟨F, hF⟩ := hf
  let Ghom : C.op ⊗ (Δ[1] : SSet.{u}) ⟶ M.total.op :=
    (C.op ◁ (stdSimplex.opIso.{u} ⦋1⦌).inv) ≫ (opProdIso C Δ[1]).inv ≫ opFunctor.map F.hom
  let G : M.op.Cylinder (opFunctor.map f ≫ M.op.sourceInclusion) M.op.targetInclusion :=
    { hom := Ghom
      over := by
        dsimp only [Ghom, IntervalCorrespondence.op]
        rw [Category.assoc, Category.assoc, ← opFunctor.map_comp_assoc, F.over,
          opProdIso_inv_op_snd_assoc, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
          Iso.inv_hom_id, Category.comp_id]
      atSource := by
        rw [M.op_sourceInclusion]
        change IntervalCorrespondence.intervalFace C.op 0 ≫ Ghom =
          opFunctor.map f ≫ opFunctor.map M.targetInclusion
        rw [← opFunctor.map_comp]
        dsimp only [Ghom]
        calc
          IntervalCorrespondence.intervalFace C.op 0 ≫
              (C.op ◁ (stdSimplex.opIso.{u} ⦋1⦌).inv) ≫ (opProdIso C Δ[1]).inv ≫
              opFunctor.map F.hom
              = (IntervalCorrespondence.intervalFace C.op 0 ≫
                  (C.op ◁ (stdSimplex.opIso.{u} ⦋1⦌).inv) ≫ (opProdIso C Δ[1]).inv) ≫
                  opFunctor.map F.hom := by simp only [Category.assoc]
          _ = opFunctor.map (IntervalCorrespondence.intervalFace C 1) ≫ opFunctor.map F.hom := by
                rw [intervalFace_zero_opProd]
          _ = opFunctor.map (IntervalCorrespondence.intervalFace C 1 ≫ F.hom) :=
                (opFunctor.map_comp _ _).symm
          _ = opFunctor.map (f ≫ M.targetInclusion) := by rw [F.atTarget]
      atTarget := by
        rw [M.op_targetInclusion]
        change IntervalCorrespondence.intervalFace C.op 1 ≫ Ghom = opFunctor.map M.sourceInclusion
        dsimp only [Ghom]
        calc
          IntervalCorrespondence.intervalFace C.op 1 ≫
              (C.op ◁ (stdSimplex.opIso.{u} ⦋1⦌).inv) ≫ (opProdIso C Δ[1]).inv ≫
              opFunctor.map F.hom
              = (IntervalCorrespondence.intervalFace C.op 1 ≫
                  (C.op ◁ (stdSimplex.opIso.{u} ⦋1⦌).inv) ≫ (opProdIso C Δ[1]).inv) ≫
                  opFunctor.map F.hom := by simp only [Category.assoc]
          _ = opFunctor.map (IntervalCorrespondence.intervalFace C 0) ≫ opFunctor.map F.hom := by
                rw [intervalFace_one_opProd]
          _ = opFunctor.map (IntervalCorrespondence.intervalFace C 0 ≫ F.hom) :=
                (opFunctor.map_comp _ _).symm
          _ = opFunctor.map M.sourceInclusion := by rw [F.atSource] }
  refine ⟨G, fun x' ↦ ?_⟩
  have hEdge : IntervalCorrespondence.intervalEdge x' ≫ G.hom =
      opEdgeMap (IntervalCorrespondence.intervalEdge (opObjEquiv x') ≫ F.hom) := by
    change IntervalCorrespondence.intervalEdge x' ≫ Ghom = _
    dsimp only [Ghom]
    calc
      IntervalCorrespondence.intervalEdge x' ≫
          (C.op ◁ (stdSimplex.opIso.{u} ⦋1⦌).inv) ≫ (opProdIso C Δ[1]).inv ≫
          opFunctor.map F.hom
          = (IntervalCorrespondence.intervalEdge x' ≫
              (C.op ◁ (stdSimplex.opIso.{u} ⦋1⦌).inv) ≫ (opProdIso C Δ[1]).inv) ≫
              opFunctor.map F.hom := by simp only [Category.assoc]
      _ = ((stdSimplex.opIso.{u} ⦋1⦌).inv ≫
            opFunctor.map (IntervalCorrespondence.intervalEdge (opObjEquiv x'))) ≫
            opFunctor.map F.hom := by rw [intervalEdge_opProd]
      _ = opEdgeMap (IntervalCorrespondence.intervalEdge (opObjEquiv x') ≫ F.hom) := by
            dsimp only [opEdgeMap]
            rw [Category.assoc, ← opFunctor.map_comp]
  rw [hEdge]
  exact isCartesianEdge_comp_iso (stdSimplex.opIso.{u} ⦋1⦌) (hF (opObjEquiv x'))

/-- The opposite of a quasicategory adjunction `M` from `C` to `D` is a quasicategory adjunction
`M.op` from `D.op` to `C.op`. -/
def QuasicategoryAdjunction.op {C D : SSet.{u}} (M : QuasicategoryAdjunction C D) :
    QuasicategoryAdjunction D.op C.op where
  toIntervalCorrespondence := M.toIntervalCorrespondence.op
  sourceQuasicategory := by
    let : D.Quasicategory := M.targetQuasicategory
    exact quasicategory_op
  targetQuasicategory := by
    let : C.Quasicategory := M.sourceQuasicategory
    exact quasicategory_op
  cartesian :=
    isCartesianFibration_comp M.cocartesian (isCartesianFibration_of_isIso _)
  cocartesian := by
    change IsCartesianFibration (opFunctor.map (opFunctor.map M.projection ≫
      (stdSimplex.opIso.{u} ⦋1⦌).hom))
    rw [opFunctor.map_comp]
    refine isCartesianFibration_comp ?_ (isCartesianFibration_of_isIso _)
    have pb : IsPullback
        (SSet.opFunctorCompOpFunctorIso.hom.app M.total)
        (opFunctor.map (opFunctor.map M.projection))
        M.projection
        (SSet.opFunctorCompOpFunctorIso.hom.app Δ[1]) :=
      IsPullback.of_horiz_isIso
        ⟨(SSet.opFunctorCompOpFunctorIso.hom.naturality M.projection).symm⟩
    exact isCartesianFibration_of_isPullback pb M.cartesian

/-- Taking simplicial opposites reverses adjunctions: if `f : C ⟶ D` is left adjoint to
`g : D ⟶ C`, then `gᵒᵖ : D.op ⟶ C.op` is left adjoint to `fᵒᵖ : C.op ⟶ D.op`. -/
theorem IsQuasicategoryLeftAdjoint.op {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint f g) :
    IsQuasicategoryLeftAdjoint (opFunctor.map g) (opFunctor.map f) := by
  obtain ⟨M, hf, hg⟩ := hAdj
  exact ⟨M.op, hg.op_isAssociatedLeft, hf.op_isAssociatedRight⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.2.3.5 (second clause)**
([April 9, 2017, printed p. 349](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=367)).
If `f : C ⟶ D` is a functor between ∞-categories with a right adjoint `g : D ⟶ C`, then
`g` preserves all limits which exist in `D`. -/
theorem IsQuasicategoryLeftAdjoint.isLimitDiagram_comp
    {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint f g)
    (pBar : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ D) (hpBar : IsLimitDiagram pBar) :
    IsLimitDiagram (pBar ≫ g) := by
  obtain ⟨M, hf, hg⟩ := hAdj
  let : C.Quasicategory := M.sourceQuasicategory
  let : D.Quasicategory := M.targetQuasicategory
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : C.op.op.Quasicategory := quasicategory_op (X := C.op)
  let : D.op.op.Quasicategory := quasicategory_op (X := D.op)
  let invK : K.op.op ≅ K := SSet.opFunctorCompOpFunctorIso.app K
  let invD : D.op.op ≅ D := SSet.opFunctorCompOpFunctorIso.app D
  let invC : C.op.op ≅ C := SSet.opFunctorCompOpFunctorIso.app C
  let r : simplicialJoin (Δ[0] : SSet.{u}) K.op.op ⟶ D.op.op :=
    simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ invK.hom) ≫ pBar ≫ invD.inv
  have hr : IsLimitDiagram r := by
    have h1 : IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ invK.hom) ≫ pBar) :=
      (isLimitDiagram_precomp_iso_iff invK pBar).2 hpBar
    rw [show r = (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ invK.hom) ≫ pBar) ≫ invD.inv by
      dsimp only [r]; rw [Category.assoc]]
    exact (isLimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso _) _).2 h1
  let : opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let qBar : simplicialJoin K.op (Δ[0] : SSet.{u}) ⟶ D.op :=
    opFunctor.preimage ((oppositeUnderJoinSimplexIso K.op ⦋0⦌).hom ≫ r)
  have hqBar_opp : oppositeCoconeDiagram qBar = r := by
    dsimp only [oppositeCoconeDiagram, qBar]
    rw [Functor.map_preimage, Iso.inv_hom_id_assoc]
  have hqBar_colim : IsColimitDiagram qBar :=
    (isColimitDiagram_iff_isLimitDiagram_opposite qBar).2 (by rwa [hqBar_opp])
  have hqBar_g_colim : IsColimitDiagram (qBar ≫ opFunctor.map g) :=
    IsQuasicategoryLeftAdjoint.isColimitDiagram_comp
      (IsQuasicategoryLeftAdjoint.op ⟨M, hf, hg⟩) qBar hqBar_colim
  have hr_g_lim : IsLimitDiagram (r ≫ opFunctor.map (opFunctor.map g)) := by
    have h := (isColimitDiagram_iff_isLimitDiagram_opposite (qBar ≫ opFunctor.map g)).1 hqBar_g_colim
    rwa [oppositeCoconeDiagram_postcomp, hqBar_opp] at h
  have hnat : invD.inv ≫ opFunctor.map (opFunctor.map g) = g ≫ invC.inv :=
    SSet.opFunctorCompOpFunctorIso.inv.naturality g
  have hEq : r ≫ opFunctor.map (opFunctor.map g) =
      (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ invK.hom) ≫ (pBar ≫ g)) ≫ invC.inv := by
    dsimp only [r]
    rw [Category.assoc, Category.assoc, hnat, Category.assoc, Category.assoc]
  rw [hEq] at hr_g_lim
  have hpre : IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ invK.hom) ≫ (pBar ≫ g)) :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso _) _).1 hr_g_lim
  exact (isLimitDiagram_precomp_iso_iff invK (pBar ≫ g)).1 hpre

end

end HigherToposTheory
