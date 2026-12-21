module

public import HigherToposTheory.Chapter5.KappaContinuity
public import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import HigherToposTheory.Chapter1.SimplicialJoinStructure
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter2.SimplicialJoinSlice
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter4.WeaklyContractibleRightAnodyneJoins
import HigherToposTheory.Chapter5.FilteredContractible
import LeanFormalizations.Quasicategories.CardinalSmallness
import LeanFormalizations.Quasicategories.QuasicategoryReplacement
import all HigherToposTheory.Chapter2.InfinityColimits
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Filtered colimits in undercategories

[HTT Lemma 5.4.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=460)
(April 2017, printed p. 442), at the common-universe scope described below. If a
quasicategory `C` in `SSet.{u}` admits `τ`-filtered colimits indexed by shapes in
`SSet.{u}`, then so does the undercategory `C_{p/}` of every diagram `p : K ⟶ C` with
`K` in `SSet.{u}`. The simplicial set `K` need not be an ∞-category.

The printed proof is followed, with three steps made explicit.

* `isKappaFiltered_simplicialJoin`. The source asserts without proof that `K ⋆ I` is
  `τ`-filtered when `I` is. For a quasicategory `K` we check the right-cone extension
  condition directly. A `τ`-small diagram `T ⟶ K ⋆ I` meets `I` in a `τ`-small
  pullback `P`. The diagram factors through `K ⋆ P` by
  `existsUnique_simplicialJoinRightLift`. A cone on `P` in `I` then extends the
  diagram over `T ⋆ Δ⁰`, through `(K ⋆ P) ⋆ Δ⁰ ≅ K ⋆ (P ⋆ Δ⁰)`.
* `HasKappaFilteredColimits.exists_colimit_simplicialJoin`. The source assumes without
  loss of generality that `K` is an ∞-category. Here an inner anodyne map
  `j : K ⟶ K'` to the shared quasicategory replacement justifies this. A diagram on
  `K ⋆ I` extends over `K' ⋆ I`, through the overcategory of its restriction to `I`.
  The map `j ⋆ 𝟙 I` is right anodyne (HTT Lemma 4.2.3.6, since `I` is weakly
  contractible by HTT Lemma 5.3.1.20), hence cofinal. Restricting a colimit along it
  gives a colimit of the original diagram.
* `isColimitDiagram_iff_isColimitDiagram_joinTranspose`. Reassociating the join
  identifies the iterated undercategory `(C_{p/})_{q₀/}` with `C_{q/}`, where
  `q : K ⋆ I ⟶ C` classifies `q₀ : I ⟶ C_{p/}`
  (`simplicialUndercategoryIteratedIso`). A cone on `q₀` is therefore a colimit
  in `C_{p/}` exactly when the cone on `q` that it classifies is a colimit in `C`.
  The case `I = Δ⁰` corresponds, in the inverse direction, to the public
  `simplicialUndercategoryConeIso` in `HigherToposTheory.Chapter4.RelativeColimits`
  and to a private copy in `HigherToposTheory.Chapter5.AdjointColimitLemmas`. The
  associator lemmas here are adapted from the latter.

## Universe scope

`HasKappaFilteredColimits C τ` quantifies over `τ`-filtered shapes in `SSet.{u}`, the
universe of `C`. Everything here is proved at that common-universe scope. The shapes
`I`, the diagram shape `K` and `C` all lie in `SSet.{u}`, so `K ⋆ I` is again an
admissible shape. The regular cardinal may lie in an independent universe.

For small shapes in a universe below that of `C`, see
`HigherToposTheory.Chapter5.SmallUndercategoryFilteredColimits`. Its indexed
colimit-existence property agrees with the one used here when the universes coincide.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

private def joinAssoc (X Y Z : SSet.{u}) :
    simplicialJoin (simplicialJoin X Y) Z ≅ simplicialJoin X (simplicialJoin Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator X Y Z

private theorem inl_joinAssoc_hom (X Y Z : SSet.{u}) :
    simplicialJoinInl (simplicialJoin X Y) Z ≫ (joinAssoc X Y Z).hom =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInl Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator X Y Z

private theorem mapInl_joinAssoc_inv (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInl Y Z) ≫ (joinAssoc X Y Z).inv =
      simplicialJoinInl (simplicialJoin X Y) Z := by
  rw [Iso.comp_inv_eq, inl_joinAssoc_hom]

private theorem inl_joinAssoc_inv (X Y Z : SSet.{u}) :
    simplicialJoinInl X (simplicialJoin Y Z) ≫ (joinAssoc X Y Z).inv =
      simplicialJoinInl X Y ≫ simplicialJoinInl (simplicialJoin X Y) Z := by
  rw [← mapInl_joinAssoc_inv, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]

private theorem joinAssoc_naturality_right (X Y : SSet.{u}) {Z Z' : SSet.{u}} (f : Z' ⟶ Z) :
    simplicialJoinBifunctor.map (𝟙 (simplicialJoin X Y) ×ₘ f) ≫ (joinAssoc X Y Z).hom =
      (joinAssoc X Y Z').hom ≫
        simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinBifunctor.map (𝟙 Y ×ₘ f)) := by
  have h : simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (𝟙 X ×ₘ 𝟙 Y) ×ₘ f) ≫
      (joinAssoc X Y Z).hom = (joinAssoc X Y Z').hom ≫
        simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinBifunctor.map (𝟙 Y ×ₘ f)) :=
    LeanFormalizations.Quasicategories.simplicialJoinAssociator_naturality (𝟙 X) (𝟙 Y) f
  have hid : simplicialJoinBifunctor.map (𝟙 X ×ₘ 𝟙 Y) = 𝟙 (simplicialJoin X Y) :=
    simplicialJoinBifunctor.map_id (X, Y)
  rwa [hid] at h

/-! ### Joins with filtered ∞-categories -/

/-- Joining an ∞-category on the left preserves `κ`-filteredness. This is the
assertion "`K ⋆ I` is `τ`-filtered" in the proof of HTT Lemma 5.4.5.14, for an
∞-category `K`. Only the part of a `κ`-small diagram lying over `I` needs a cone. -/
theorem isKappaFiltered_simplicialJoin (K : SSet.{u}) [K.Quasicategory] {I : SSet.{u}}
    {κ : Cardinal.{v}} (hI : IsKappaFiltered I κ) : IsKappaFiltered (simplicialJoin K I) κ := by
  have : I.Quasicategory := hI.1
  refine ⟨quasicategory_simplicialJoin K I, hI.2.1, fun T hT a ↦ ?_⟩
  have : Mono (simplicialJoinInr K I) := LeanFormalizations.Quasicategories.mono_inr K I
  let P := pullback a (simplicialJoinInr K I)
  have hP : HasCardinalLT P.N κ :=
    LeanFormalizations.Quasicategories.IsKappaSmall.of_mono hT (pullback.fst a _)
  obtain ⟨h, hh⟩ := hI.2.2 hP (pullback.snd a (simplicialJoinInr K I))
  obtain ⟨f₀, ⟨hf₀, -⟩, -⟩ :=
    existsUnique_simplicialJoinRightLift a (pullback.snd a _) (𝟙 P) (Category.id_comp _)
  let f : T ⟶ simplicialJoin K P := f₀
  have hf : f ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ pullback.snd a (simplicialJoinInr K I)) =
    a := hf₀
  refine ⟨simplicialRightConeFunctor.map f ≫ (joinAssoc K P Δ[0]).hom ≫
    simplicialJoinBifunctor.map (𝟙 K ×ₘ h), ?_⟩
  change simplicialJoinInl T Δ[0] ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    (joinAssoc K P Δ[0]).hom ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ h) = a
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInl _ _), inl_joinAssoc_hom, ← Functor.map_comp,
    prod_comp, Category.id_comp]
  exact (congrArg (fun g ↦ f ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ g)) hh).trans hf

/-! ### Iterated undercategories -/

section Iterated

variable {K I C : SSet.{u}} {p : K ⟶ C}

/-- Extensions of `q₀` over `I ⋆ Z` in `C_{p/}` are the extensions over `(K ⋆ I) ⋆ Z` of the
diagram that `q₀` classifies. -/
private def iteratedJoinEquiv (q₀ : I ⟶ simplicialUndercategory p) (Z : SSet.{u}) :
    { w : simplicialJoin I Z ⟶ simplicialUndercategory p // simplicialJoinInl I Z ≫ w = q₀ } ≃
      { v : simplicialJoin (simplicialJoin K I) Z ⟶ C //
        simplicialJoinInl (simplicialJoin K I) Z ≫ v =
          (simplicialUndercategoryHomEquiv p I q₀).val } where
  toFun w := ⟨(joinAssoc K I Z).hom ≫ (simplicialUndercategoryHomEquiv p _ w.1).val, by
    rw [← Category.assoc, inl_joinAssoc_hom, ← simplicialUndercategoryHomEquiv_naturality, w.2]⟩
  invFun v := ⟨(simplicialUndercategoryHomEquiv p _).symm ⟨(joinAssoc K I Z).inv ≫ v.1, by
      rw [← Category.assoc, inl_joinAssoc_inv, Category.assoc, v.2,
        (simplicialUndercategoryHomEquiv p I q₀).2]⟩, by
    apply (simplicialUndercategoryHomEquiv p I).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply, ← Category.assoc,
      mapInl_joinAssoc_inv, v.2]⟩
  left_inv w := by
    apply Subtype.ext
    apply (simplicialUndercategoryHomEquiv p _).injective
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
  right_inv v := by
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply, Iso.hom_inv_id_assoc]

private def iteratedHomEquiv (q₀ : I ⟶ simplicialUndercategory p) (Z : SSet.{u}) :
    (Z ⟶ simplicialUndercategory q₀) ≃
      (Z ⟶ simplicialUndercategory (simplicialUndercategoryHomEquiv p I q₀).val) :=
  (simplicialUndercategoryHomEquiv q₀ Z).trans
    ((iteratedJoinEquiv q₀ Z).trans (simplicialUndercategoryHomEquiv _ Z).symm)

private theorem iteratedHomEquiv_val (q₀ : I ⟶ simplicialUndercategory p) {Z : SSet.{u}}
    (g : Z ⟶ simplicialUndercategory q₀) :
    (simplicialUndercategoryHomEquiv _ Z (iteratedHomEquiv q₀ Z g)).val =
      (joinAssoc K I Z).hom ≫
        (simplicialUndercategoryHomEquiv p _ (simplicialUndercategoryHomEquiv q₀ Z g).val).val := by
  simp only [iteratedHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

private theorem iteratedHomEquiv_naturality (q₀ : I ⟶ simplicialUndercategory p)
    {Z Z' : SSet.{u}} (f : Z' ⟶ Z) (g : Z ⟶ simplicialUndercategory q₀) :
    iteratedHomEquiv q₀ Z' (f ≫ g) = f ≫ iteratedHomEquiv q₀ Z g := by
  apply (simplicialUndercategoryHomEquiv _ Z').injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_naturality, iteratedHomEquiv_val, iteratedHomEquiv_val,
    simplicialUndercategoryHomEquiv_naturality, simplicialUndercategoryHomEquiv_naturality,
    ← Category.assoc, ← joinAssoc_naturality_right, Category.assoc]

/-- Reassociating `(K ⋆ I) ⋆ Z ≅ K ⋆ (I ⋆ Z)` identifies the iterated undercategory
`(C_{p/})_{q₀/}` with `C_{q/}`, where `q : K ⋆ I ⟶ C` classifies `q₀ : I ⟶ C_{p/}`. -/
def simplicialUndercategoryIteratedIso (q₀ : I ⟶ simplicialUndercategory p) :
    simplicialUndercategory q₀ ≅
      simplicialUndercategory (simplicialUndercategoryHomEquiv p I q₀).val :=
  Yoneda.ext _ _ (fun g ↦ iteratedHomEquiv q₀ _ g) (fun g ↦ (iteratedHomEquiv q₀ _).symm g)
    (fun g ↦ Equiv.symm_apply_apply _ g) (fun g ↦ Equiv.apply_symm_apply _ g)
    (fun f g ↦ iteratedHomEquiv_naturality q₀ f g)

private theorem comp_simplicialUndercategoryIteratedIso_hom (q₀ : I ⟶ simplicialUndercategory p)
    {Z : SSet.{u}} (g : Z ⟶ simplicialUndercategory q₀) :
    g ≫ (simplicialUndercategoryIteratedIso q₀).hom = iteratedHomEquiv q₀ Z g := by
  have h : (simplicialUndercategoryIteratedIso q₀).hom = iteratedHomEquiv q₀ _ (𝟙 _) := rfl
  rw [h, ← iteratedHomEquiv_naturality, Category.comp_id]

/-- On an arbitrary probe `Z`, `simplicialUndercategoryIteratedIso` sends a map into
`(C_{p/})_{q₀/}` to the reassociated join extension that its transpose classifies. -/
theorem simplicialUndercategoryHomEquiv_comp_iteratedIso_hom
    (q₀ : I ⟶ simplicialUndercategory p) {Z : SSet.{u}} (g : Z ⟶ simplicialUndercategory q₀) :
    (simplicialUndercategoryHomEquiv _ Z (g ≫ (simplicialUndercategoryIteratedIso q₀).hom)).val =
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator K I Z).hom ≫
        (simplicialUndercategoryHomEquiv p _ (simplicialUndercategoryHomEquiv q₀ Z g).val).val := by
  rw [comp_simplicialUndercategoryIteratedIso_hom, iteratedHomEquiv_val]
  rfl

/-- The vertex of `C_{q/}` corresponding to a cone `c` on `q₀` in `C_{p/}` is the reassociated
cone that `c` classifies. -/
theorem simplicialUndercategoryIteratedIso_vertex
    (c : simplicialRightCone I ⟶ simplicialUndercategory p) :
    (simplicialUndercategoryVertexEquiv _
      ((simplicialUndercategoryIteratedIso (simplicialJoinInl I Δ[0] ≫ c)).hom.app (op ⦋0⦌)
        ((simplicialUndercategoryVertexEquiv _).symm ⟨c, rfl⟩))).val =
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator K I Δ[0]).hom ≫
        (simplicialUndercategoryHomEquiv p (simplicialJoin I Δ[0]) c).val := by
  let q₀ := simplicialJoinInl I Δ[0] ≫ c
  let x := (simplicialUndercategoryVertexEquiv q₀).symm ⟨c, rfl⟩
  have hy : SSet.yonedaEquiv.symm ((simplicialUndercategoryIteratedIso q₀).hom.app (op ⦋0⦌) x) =
      SSet.yonedaEquiv.symm x ≫ (simplicialUndercategoryIteratedIso q₀).hom := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hx : (simplicialUndercategoryHomEquiv q₀ Δ[0] (SSet.yonedaEquiv.symm x)).val = c := by
    change (simplicialUndercategoryVertexEquiv q₀ x).val = c
    rw [Equiv.apply_symm_apply]
  rw [simplicialUndercategoryVertexEquiv_apply_val, hy, comp_simplicialUndercategoryIteratedIso_hom,
    iteratedHomEquiv_val, hx]
  rfl

/-- A cone `c` on a diagram in `C_{p/}` is a colimit diagram exactly when the reassociated cone
`(K ⋆ I) ⋆ Δ⁰ ⟶ C` that it classifies is one. This is the identification of the colimit in the
proof of HTT Lemma 5.4.5.14. -/
theorem isColimitDiagram_iff_isColimitDiagram_joinTranspose
    (c : simplicialRightCone I ⟶ simplicialUndercategory p) :
    IsColimitDiagram c ↔ IsColimitDiagram
      ((LeanFormalizations.Quasicategories.simplicialJoinAssociator K I Δ[0]).hom ≫
        (simplicialUndercategoryHomEquiv p (simplicialJoin I Δ[0]) c).val) := by
  let q₀ := simplicialJoinInl I Δ[0] ≫ c
  let x := (simplicialUndercategoryVertexEquiv q₀).symm ⟨c, rfl⟩
  refine (isInitial_iff_of_iso (simplicialUndercategoryIteratedIso q₀) x).trans ?_
  refine (isInfinityColimit_iff_isColimitDiagram _ _).trans ?_
  exact Iff.of_eq (congrArg (IsColimitDiagram (K := simplicialJoin K I))
    (simplicialUndercategoryIteratedIso_vertex c))

end Iterated

/-! ### Colimits indexed by joins -/

/-- If `C` admits `κ`-filtered colimits of shapes in its universe, then every diagram
`K ⋆ I ⟶ C` with `I` `κ`-filtered has a colimit, for an arbitrary `K` in that universe.
The proof replaces `K` by an ∞-category, the reduction made at the start of the proof of
HTT Lemma 5.4.5.14. -/
theorem HasKappaFilteredColimits.exists_colimit_simplicialJoin {C : SSet.{u}}
    {κ : Cardinal.{v}} (hC : HasKappaFilteredColimits C κ) (K : SSet.{u}) {I : SSet.{u}}
    (hI : IsKappaFiltered I κ) (q : simplicialJoin K I ⟶ C) :
    ∃ c : simplicialRightCone (simplicialJoin K I) ⟶ C,
      simplicialRightConeDiagram.app _ ≫ c = q ∧ IsColimitDiagram c := by
  have := hC.quasicategory
  let K' := SSet.quasicategoryReplacement.obj K
  let j : K ⟶ K' := SSet.quasicategoryReplacementUnit.app K
  have hj := SSet.innerAnodyneExtensions_quasicategoryReplacementUnit K
  have : Mono j := anodyneExtensions_le_monomorphisms _ (innerAnodyneExtensions_le _ hj)
  let qI := simplicialJoinInr K I ≫ q
  have := quasicategory_simplicialOvercategory qI
  have : HasLiftingProperty j (terminal.from (simplicialOvercategory qI)) :=
    hj _ (mem_innerFibrations _)
  let x := (simplicialOvercategoryHomEquiv qI K).symm ⟨q, rfl⟩
  have sq : CommSq x j (terminal.from _) (terminal.from K') := ⟨terminal.hom_ext _ _⟩
  let q' := (simplicialOvercategoryHomEquiv qI K' sq.lift).val
  have hq' : simplicialJoinBifunctor.map (j ×ₘ 𝟙 I) ≫ q' = q := by
    rw [← simplicialOvercategoryHomEquiv_naturality, sq.fac_left, Equiv.apply_symm_apply]
  obtain ⟨c', hc', hcol⟩ := hC.exists_colimit (isKappaFiltered_simplicialJoin K' hI) q'
  have hcof : IsCofinal (simplicialJoinBifunctor.map (j ×ₘ 𝟙 I)) :=
    isCofinal_of_isRightAnodyne
      (isRightAnodyne_simplicialJoin_map_of_weaklyContractible j hI.isWeaklyContractible)
  refine ⟨simplicialRightConeFunctor.map (simplicialJoinBifunctor.map (j ×ₘ 𝟙 I)) ≫ c', ?_,
    (hcof.isColimitDiagram_reindex_iff c').2 hcol⟩
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map, Category.assoc,
    hc', hq']

/-! ### HTT Lemma 5.4.5.14 -/

/-- **HTT Lemma 5.4.5.14**, at the common-universe scope. If `C` admits `τ`-filtered colimits
of shapes in its universe, then so does the undercategory `C_{p/}` of every diagram
`p : K ⟶ C` with `K` in that universe. A large `C` with small shapes is not covered. -/
theorem HasKappaFilteredColimits.simplicialUndercategory {K C : SSet.{u}} {τ : Cardinal.{v}}
    (hC : HasKappaFilteredColimits C τ) (p : K ⟶ C) :
    HasKappaFilteredColimits (simplicialUndercategory p) τ := by
  have := hC.quasicategory
  refine ⟨quasicategory_simplicialUndercategory p, hC.isRegular, fun {I} hI q₀ ↦ ?_⟩
  let q := (simplicialUndercategoryHomEquiv p I q₀).val
  obtain ⟨c', hc', hcol⟩ := hC.exists_colimit_simplicialJoin K hI q
  let d : simplicialJoin (simplicialJoin K I) Δ[0] ⟶ C := c'
  have hd : simplicialJoinInl (simplicialJoin K I) Δ[0] ≫ d = q := hc'
  have hw : simplicialJoinInl K (simplicialJoin I Δ[0]) ≫ (joinAssoc K I Δ[0]).inv ≫ d = p := by
    rw [← Category.assoc, inl_joinAssoc_inv, Category.assoc, hd]
    exact (simplicialUndercategoryHomEquiv p I q₀).2
  let c := (simplicialUndercategoryHomEquiv p (simplicialJoin I Δ[0])).symm
    ⟨(joinAssoc K I Δ[0]).inv ≫ d, hw⟩
  have hc : (simplicialUndercategoryHomEquiv p (simplicialJoin I Δ[0]) c).val =
      (joinAssoc K I Δ[0]).inv ≫ d := by
    simp only [c, Equiv.apply_symm_apply]
  refine ⟨c, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv p I).injective
    apply Subtype.ext
    change (simplicialUndercategoryHomEquiv p I (simplicialJoinInl I Δ[0] ≫ c)).val = q
    rw [simplicialUndercategoryHomEquiv_naturality, hc, ← Category.assoc, mapInl_joinAssoc_inv, hd]
  · refine (isColimitDiagram_iff_isColimitDiagram_joinTranspose (p := p) c).2 ?_
    change IsColimitDiagram ((joinAssoc K I Δ[0]).hom ≫
      (simplicialUndercategoryHomEquiv p (simplicialJoin I Δ[0]) c).val)
    rw [hc, Iso.hom_inv_id_assoc]
    exact hcol

end

end HigherToposTheory
