module

public import HigherToposTheory.Chapter5.IndObjects
public import HigherToposTheory.Chapter5.KappaClosed

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.CompactYonedaInInd
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.IndNCategories
import HigherToposTheory.Chapter5.IndYonedaColimits
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import HigherToposTheory.Chapter5.RightExactColimits
import HigherToposTheory.Chapter5.SmallLimitsOpposite

/-!
# Characterization of Ind-objects (HTT Corollary 5.3.5.4)

Formalizes [HTT Corollary 5.3.5.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=422)
(April 9, 2017, printed p. 404):

1. **`(1) ↔ (2)`** (`isIndObject_iff_exists_filteredYonedaColimit`,
   `isIndObject_iff_exists_filteredYonedaColimit_small`): for a small quasicategory `C : SSet.{u}`
   and an arbitrary regular cardinal `κ : Cardinal.{v}`, a presheaf `F ∈ P(C)` satisfies
   `IsIndObject C κ F` precisely when `F` arises as a colimit in `P(C)` of `j ∘ p` for a small
   `κ`-filtered quasicategory `I`.
2. **`(2) ↔ (3)`** (`isIndObject_iff_preservesKappaSmallLimits`): when `C : SSet.{u}` is
   `κ`-closed (`IsKappaClosed C κ`, with `κ : Cardinal.{u}` regular), `F` satisfies
   `IsIndObject C κ F` precisely when `printedPresheafMap C F` preserves all `κ`-small limit
   diagrams.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private abbrev liftU := SSet.uliftFunctor.{u + 1, u}

/-! ### Section 1: HTT Corollary 5.3.5.4 (1) ↔ (2) -/

/-- **HTT Corollary 5.3.5.4 `(1) ↔ (2)`** (degreewise `u`-small index `I : SSet.{u + 1}`):
A presheaf `F ∈ P(C)` is a `κ`-Ind-object if and only if there exist a degreewise `u`-small
`κ`-filtered quasicategory `I`, a diagram `p : I ⟶ liftU C`, and a colimit cone `c` in `P(C)`
extending `p ≫ printedYonedaEmbedding C` with apex `F`. -/
theorem isIndObject_iff_exists_filteredYonedaColimit_small
    {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (F : (printedPresheaves C) _⦋0⦌) :
    IsIndObject C κ F ↔
      ∃ (I : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} I)
        (p : I ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C)
        (c : simplicialRightCone I ⟶ printedPresheaves C),
        IsKappaFiltered I κ ∧
        simplicialRightConeDiagram.app I ≫ c = p ≫ printedYonedaEmbedding C ∧
        IsColimitDiagram c ∧
        SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ c) = F := by
  constructor
  · intro hInd
    refine ⟨printedYonedaDensityIndex C F, printedYonedaDensityIndex_degreewiseSmall C F,
      PointwiseKanExtension.linkProjection (printedYonedaEmbedding C) (SSet.const F),
      printedYonedaDensityCone C F,
      (isKappaFiltered_printedYonedaDensityIndex_iff F).2 hInd,
      printedYonedaDensityCone_diagram C F,
      isColimitDiagram_printedYonedaDensityCone C F, ?_⟩
    rw [printedYonedaDensityCone_apex, SSet.yonedaEquiv_const]
  · rintro ⟨I, _, p, c, hI, hp, hc, hF⟩
    rw [← hF]
    refine isIndObject_colimitApex hI c hc fun x ↦ ?_
    rw [hp]
    change IsIndObject C κ (printedYonedaVertex (p.app (op ⦋0⦌) x).down)
    exact isIndObject_printedYonedaVertex hκ _

/-- **HTT Corollary 5.3.5.4 `(1) ↔ (2)`** (`u`-small index `I : SSet.{u}`):
A presheaf `F ∈ P(C)` is a `κ`-Ind-object if and only if there exist a small `κ`-filtered
quasicategory `I : SSet.{u}`, a diagram `p : I ⟶ C`, and a colimit cone `c` in `P(C)`
extending `liftU.map p ≫ printedYonedaEmbedding C` with apex `F`. -/
theorem isIndObject_iff_exists_filteredYonedaColimit
    {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (F : (printedPresheaves C) _⦋0⦌) :
    IsIndObject C κ F ↔
      ∃ (I : SSet.{u}) (p : I ⟶ C)
        (c : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj I) ⟶ printedPresheaves C),
        IsKappaFiltered I κ ∧
        simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj I) ≫ c =
          (SSet.uliftFunctor.{u + 1, u}).map p ≫ printedYonedaEmbedding C ∧
        IsColimitDiagram c ∧
        SSet.yonedaEquiv
          (simplicialRightConePoint.app ((SSet.uliftFunctor.{u + 1, u}).obj I) ≫ c) = F := by
  constructor
  · intro hInd
    let K := printedYonedaDensityIndex C F
    let : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall C F
    let I : SSet.{u} := FunctorToTypes.shrink.{u} K
    let e : liftU.obj I ≅ K := simplicialShrinkLiftIso K
    let p : I ⟶ C := fullyFaithfulSSetULift.preimage
      (e.hom ≫ PointwiseKanExtension.linkProjection (printedYonedaEmbedding C) (SSet.const F))
    let c : simplicialRightCone (liftU.obj I) ⟶ printedPresheaves C :=
      simplicialRightConeFunctor.map e.hom ≫ printedYonedaDensityCone C F
    have hK : IsKappaFiltered K κ :=
      (isKappaFiltered_printedYonedaDensityIndex_iff F).2 hInd
    have hI : IsKappaFiltered I κ :=
      (isKappaFiltered_iff_shared I κ).2
        ((isKappaFiltered_ulift_iff I κ).1
          ((isKappaFiltered_iff_shared (liftU.obj I) κ).1 ((isKappaFiltered_iff_of_iso e κ).2 hK)))
    refine ⟨I, p, c, hI, ?_, ?_, ?_⟩
    · dsimp only [c]
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality e.hom, Functor.id_map,
        Category.assoc, printedYonedaDensityCone_diagram, ← Category.assoc,
        fullyFaithfulSSetULift.map_preimage]
    · exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) _).1
        (isColimitDiagram_printedYonedaDensityCone C F)
    · dsimp only [c]
      have hpt : simplicialRightConePoint.app (liftU.obj I) ≫
            simplicialRightConeFunctor.map e.hom = simplicialRightConePoint.app K :=
        (simplicialRightConePoint.naturality e.hom).symm.trans (Category.id_comp _)
      rw [← Category.assoc, hpt, printedYonedaDensityCone_apex, SSet.yonedaEquiv_const]
  · rintro ⟨I, p, c, hI, hp, hc, hF⟩
    exact (isIndObject_iff_exists_filteredYonedaColimit_small hκ F).2
      ⟨liftU.obj I, fun _ ↦ small_of_injective ULift.down_injective, liftU.map p, c,
        (isKappaFiltered_iff_shared (liftU.obj I) κ).2
          ((isKappaFiltered_ulift_iff I κ).2 ((isKappaFiltered_iff_shared I κ).1 hI)),
        hp, hc, hF⟩

/-! ### Section 2: HTT Corollary 5.3.5.4 (2) ↔ (3) when `C` is `κ`-closed -/

set_option backward.isDefEq.respectTransparency false in
private def overcategoryBaseChangeIso {K₁ K₂ D₁ D₂ : SSet.{u}}
    {p₁ : K₁ ⟶ D₁} {p₂ : K₂ ⟶ D₂}
    (eK : K₁ ≅ K₂) (eD : D₁ ≅ D₂) (hp : p₁ ≫ eD.hom = eK.hom ≫ p₂) :
    simplicialOvercategory p₁ ≅ simplicialOvercategory p₂ where
  hom := simplicialOvercategoryChange p₁ eK.inv eD.hom (by
    rw [hp, ← Category.assoc, Iso.inv_hom_id, Category.id_comp])
  inv := simplicialOvercategoryChange p₂ eK.hom eD.inv (by
    rw [← Category.assoc, ← hp, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  hom_inv_id := by
    apply (simplicialOvercategoryHomEquiv p₁ _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_change,
      ← Category.id_comp (simplicialOvercategoryChange p₁ _ _ _),
      simplicialOvercategoryHomEquiv_change, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, ← Category.assoc, ← Functor.map_comp]
    have hprod : Prod.mkHom (𝟙 (simplicialOvercategory p₁)) eK.hom ≫
        Prod.mkHom (𝟙 (simplicialOvercategory p₁)) eK.inv = 𝟙 _ :=
      Prod.ext (Category.id_comp _) eK.hom_inv_id
    rw [hprod, CategoryTheory.Functor.map_id, Category.id_comp]
  inv_hom_id := by
    apply (simplicialOvercategoryHomEquiv p₂ _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_change,
      ← Category.id_comp (simplicialOvercategoryChange p₂ _ _ _),
      simplicialOvercategoryHomEquiv_change, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← Category.assoc, ← Functor.map_comp]
    have hprod : Prod.mkHom (𝟙 (simplicialOvercategory p₂)) eK.inv ≫
        Prod.mkHom (𝟙 (simplicialOvercategory p₂)) eK.hom = 𝟙 _ :=
      Prod.ext (Category.id_comp _) eK.inv_hom_id
    rw [hprod, CategoryTheory.Functor.map_id, Category.id_comp]

private theorem isKappaFiltered_op_pointUndercategory {S : SSet.{u}} [S.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (x : S _⦋0⦌) :
    IsKappaFiltered (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ S)).op κ := by
  let : S.op.Quasicategory := quasicategory_op
  let e := simplicialUndercategoryOpIso (SSet.const x : (Δ[0] : SSet.{u}) ⟶ S)
  let ePt := stdSimplex.opIso.{u} ⦋0⦌
  have hpt : SSet.opFunctor.map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ S) ≫ 𝟙 S.op =
      ePt.hom ≫ SSet.const (SSet.opObjEquiv.symm x) := by
    rw [Category.comp_id]
    ext d s; rfl
  let eOver := overcategoryBaseChangeIso ePt (Iso.refl S.op) hpt
  exact (isKappaFiltered_iff_of_iso (e ≪≫ eOver) κ).2
    (isKappaFiltered_simplicialOvercategory_point hκ (SSet.opObjEquiv.symm x))

private theorem small_of_hasCardinalLT_N {K : SSet.{u + 1}} {κ : Cardinal.{u}}
    (hK : HasCardinalLT K.N κ) : FunctorToTypes.Small.{u} K := by
  have hN : Small.{u} K.N := by
    have hlt : Cardinal.mk K.N < Cardinal.lift.{u + 1, u} κ := by
      have h' : Cardinal.lift.{u, u + 1} (Cardinal.mk K.N) < Cardinal.lift.{u + 1, u} κ := hK
      rwa [Cardinal.lift_id'.{u, u + 1}] at h'
    have hle : Cardinal.mk K.N ≤ Cardinal.mk (ULift.{u + 1, u} κ.out) := by
      rw [Cardinal.mk_uLift, Cardinal.mk_out]
      exact hlt.le
    obtain ⟨emb⟩ := (Cardinal.le_def _ _).1 hle
    exact small_of_injective (f := fun x : K.N ↦ (emb x).down)
      (fun x y hxy ↦ emb.injective (ULift.ext hxy))
  intro d
  match d with
  | Opposite.op n =>
    have hSurj : Function.Surjective (fun p : (x : K.N) × (n ⟶ ⦋x.dim⦌) ↦
        K.map p.2.op p.1.simplex) := by
      intro s
      obtain ⟨m, f, _, ⟨x, hx⟩, hs⟩ := K.exists_nonDegenerate s
      exact ⟨⟨SSet.N.mk x hx, f⟩, hs.symm⟩
    let : Small.{u} ((x : K.N) × (n ⟶ ⦋x.dim⦌)) := inferInstance
    exact small_of_surjective hSurj

private theorem isKappaClosed_ulift {C : SSet.{u}} {κ : Cardinal.{u}}
    (hC : IsKappaClosed C κ) : IsKappaClosed (liftU.obj C) κ where
  quasicategory := (quasicategory_ulift_iff C).2 hC.quasicategory
  isRegular := hC.isRegular
  exists_colimit {K} hK p := by
    let : (liftU.obj C).Quasicategory := (quasicategory_ulift_iff C).2 hC.quasicategory
    let : FunctorToTypes.Small.{u} K := small_of_hasCardinalLT_N hK
    let e := simplicialShrinkLiftIso K
    let K₀ : SSet.{u} := FunctorToTypes.shrink.{u} K
    have hK₀ : HasCardinalLT K₀.N κ := by
      have hEmb : Function.Injective (fun x : K₀.N ↦
          let xL : (liftU.obj K₀) _⦋x.dim⦌ := ULift.up x.simplex
          SSet.N.mk (X := K) (e.hom.app (op ⦋x.dim⦌) xL) (by
            intro hdeg
            obtain ⟨m, hm, f, y, hy⟩ := hdeg
            have hinv : xL = (liftU.obj K₀).map f.op (e.inv.app (op ⦋m⦌) y) := by
              have hn := ConcreteCategory.congr_hom (e.inv.naturality f.op) y
              have hcomp := ConcreteCategory.congr_hom
                (NatTrans.congr_app e.hom_inv_id (op ⦋x.dim⦌)) xL
              change e.inv.app (op ⦋x.dim⦌) (e.hom.app (op ⦋x.dim⦌) xL) = xL at hcomp
              rw [← hcomp, ← hy]
              exact hn
            exact x.nonDegenerate ⟨m, hm, f, (e.inv.app (op ⦋m⦌) y).down,
              (congrArg ULift.down hinv).symm⟩)) := by
        intro x y hxy
        apply (SSet.N.ext_iff x y).2
        have hdim : x.dim = y.dim := congrArg (fun z : K.N ↦ z.dim) hxy
        obtain ⟨n, a, ha⟩ := x.toS.mk_surjective
        obtain ⟨m, b, hb⟩ := y.toS.mk_surjective
        have hxn : x.dim = n := congrArg SSet.S.dim ha
        have hym : y.dim = m := congrArg SSet.S.dim hb
        have hnm : n = m := hxn.symm.trans (hdim.trans hym)
        subst hnm
        have hS : SSet.S.mk (X := K) (e.hom.app (op ⦋x.dim⦌) (ULift.up x.simplex)) =
            SSet.S.mk (X := K) (e.hom.app (op ⦋y.dim⦌) (ULift.up y.simplex)) :=
          congrArg SSet.N.toS hxy
        let liftS (s : K₀.S) : K.S :=
          SSet.S.mk (X := K) (e.hom.app (op ⦋s.dim⦌) (ULift.up s.simplex))
        have heq : e.hom.app (op ⦋n⦌) (ULift.up a) = e.hom.app (op ⦋n⦌) (ULift.up b) :=
          (SSet.S.ext_iff _ _).1 ((congrArg liftS ha).symm.trans (hS.trans (congrArg liftS hb)))
        have hab : (ULift.up a : (liftU.obj K₀) _⦋n⦌) = ULift.up b :=
          (ConcreteCategory.bijective_of_isIso (e.hom.app (op ⦋n⦌))).1 heq
        have hab' : a = b := congrArg ULift.down hab
        rw [ha, hb, hab']
      exact hK.of_injective _ hEmb
    let p₀ : K₀ ⟶ C := fullyFaithfulSSetULift.preimage (e.hom ≫ p)
    obtain ⟨f₀, hf₀, hcol₀⟩ := hC.exists_colimitDiagram hK₀ p₀
    let f₀' : simplicialRightCone K₀ ⟶ C := f₀
    let fLift : simplicialRightCone (liftU.obj K₀) ⟶ liftU.obj C :=
      IndAmbient.liftCone.{u, u + 1} f₀'
    have hcolLift : IsColimitDiagram fLift :=
      (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} f₀').2 hcol₀
    let f : simplicialRightCone K ⟶ liftU.obj C :=
      simplicialRightConeFunctor.map e.inv ≫ fLift
    have hf : simplicialRightConeDiagram.app K ≫ f = p := by
      dsimp only [f, fLift]
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality e.inv, Functor.id_map,
        Category.assoc]
      have hdiag : simplicialRightConeDiagram.app (liftU.obj K₀) ≫ IndAmbient.liftCone.{u, u + 1} f₀' =
          liftU.map (simplicialRightConeDiagram.app K₀ ≫ f₀') :=
        IndAmbient.liftCone_diagram.{u, u + 1} f₀'
      rw [hdiag]
      change e.inv ≫ liftU.map (simplicialJoinInl K₀ Δ[0] ≫ f₀) = p
      rw [hf₀, fullyFaithfulSSetULift.map_preimage, ← Category.assoc, e.inv_hom_id, Category.id_comp]
    have hcol : IsColimitDiagram f :=
      (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) fLift).1 hcolLift
    let v : (simplicialUndercategory p) _⦋0⦌ := (simplicialUndercategoryVertexEquiv p).symm ⟨f, hf⟩
    have hv : (simplicialUndercategoryVertexEquiv p v).val = f :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialUndercategoryVertexEquiv p) ⟨f, hf⟩)
    exact ⟨v, (isInfinityColimit_iff_isColimitDiagram p v).2 (hv ▸ hcol)⟩

/-- **HTT Corollary 5.3.5.4 `(2) ↔ (3)`**: for a `κ`-closed quasicategory `C : SSet.{u}` with
small regular cardinal `κ : Cardinal.{u}`, a presheaf `F ∈ P(C)` belongs to `indObjects C κ` if
and only if `printedPresheafMap C F` preserves all `κ`-small limit diagrams. -/
theorem isIndObject_iff_preservesKappaSmallLimits
    {C : SSet.{u}} {κ : Cardinal.{u}} (hC : IsKappaClosed C κ)
    (F : (printedPresheaves C) _⦋0⦌) :
    IsIndObject C κ F ↔
      ∀ ⦃K : SSet.{u + 1}⦄, HasCardinalLT K.N κ →
        ∀ ⦃q : simplicialLeftCone K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C.op⦄,
          IsLimitDiagram q → IsLimitDiagram (q ≫ printedPresheafMap C F) := by
  let : C.Quasicategory := hC.quasicategory
  let : C.op.Quasicategory := quasicategory_op
  let : (liftU.obj C.op).Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
  constructor
  · exact fun hInd _ hK _ hq ↦ hInd.isLimitDiagram_printedPresheafMap hK hq
  · intro hLim
    let f := printedPresheafMap C F
    let g : (liftU.obj C.op).op ⟶ spaces.{u}.op := SSet.opFunctor.map f
    let eBase : (liftU.obj C.op).op ≅ liftU.obj C := printedPresheafRightFibrationBaseIso C
    have hCLift : IsKappaClosed (liftU.obj C) κ := isKappaClosed_ulift hC
    let : (liftU.obj C).Quasicategory := hCLift.quasicategory
    let : ((liftU.obj C.op).op).Quasicategory := quasicategory_op
    have hCBase : IsKappaClosed (liftU.obj C.op).op κ :=
      { quasicategory := quasicategory_op
        isRegular := hC.isRegular
        exists_colimit := fun {K} hK p ↦ by
          obtain ⟨d, hd, hcol⟩ := hCLift.exists_colimitDiagram hK (p ≫ eBase.hom)
          let d' : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ (liftU.obj C.op).op := d ≫ eBase.inv
          have hd' : simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ d' = p := by
            dsimp only [d']
            rw [← Category.assoc, hd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          have hcol' : IsColimitDiagram d' :=
            (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
              (SimplicialMap.IsCategoricalEquivalence.of_isIso eBase.inv) d).2 hcol
          let v : (simplicialUndercategory p) _⦋0⦌ :=
            (simplicialUndercategoryVertexEquiv p).symm ⟨d', hd'⟩
          have hv : (simplicialUndercategoryVertexEquiv p v).val = d' :=
            congrArg Subtype.val
              (Equiv.apply_symm_apply (simplicialUndercategoryVertexEquiv p) ⟨d', hd'⟩)
          exact ⟨v, (isInfinityColimit_iff_isColimitDiagram p v).2 (hv ▸ hcol')⟩ }
    have hgRightExact : IsKappaRightExact g κ := by
      let : spaces.{u}.op.Quasicategory := quasicategory_op
      let : ((liftU.obj C.op).op.op).Quasicategory := quasicategory_op
      let : spaces.{u}.op.op.Quasicategory := quasicategory_op
      apply isKappaRightExact_of_preservesKappaSmallColimits hC.isRegular
        (fun {K} hK p ↦ hCBase.exists_colimit hK p)
      intro K hK p c hc
      let d := (simplicialUndercategoryVertexEquiv p c).val
      have hd : IsColimitDiagram d := (isInfinityColimit_iff_isColimitDiagram p c).1 hc
      have hKop : HasCardinalLT K.op.N κ :=
        (hasCardinalLT_nondegenerate_op_iff K κ).2 hK
      have hOppLim : IsLimitDiagram (oppositeCoconeDiagram d) :=
        (isColimitDiagram_iff_isLimitDiagram_opposite d).1 hd
      let eOpC : (liftU.obj C.op).op.op ≅ liftU.obj C.op :=
        SSet.opFunctorCompOpFunctorIso.app (liftU.obj C.op)
      let eOpS : spaces.{u}.op.op ≅ spaces.{u} :=
        SSet.opFunctorCompOpFunctorIso.app spaces.{u}
      have hLimImg : IsLimitDiagram (oppositeCoconeDiagram d ≫ eOpC.hom ≫ f) := by
        have hLim' : IsLimitDiagram (oppositeCoconeDiagram d ≫ eOpC.hom) :=
          (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
            (SimplicialMap.IsCategoricalEquivalence.of_isIso eOpC.hom) _).2 hOppLim
        simpa only [Category.assoc] using hLim hKop hLim'
      have hColImg : IsColimitDiagram (d ≫ g) := by
        apply (isColimitDiagram_iff_isLimitDiagram_opposite (d ≫ g)).2
        rw [oppositeCoconeDiagram_postcomp]
        have hnat : SSet.opFunctor.map g ≫ eOpS.hom = eOpC.hom ≫ f :=
          SSet.opFunctorCompOpFunctorIso.hom.naturality f
        exact (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
          (SimplicialMap.IsCategoricalEquivalence.of_isIso eOpS.hom) _).1
          (by rw [Category.assoc, hnat]; exact hLimImg)
      apply (isInfinityColimit_iff_isColimitDiagram (p ≫ g) _).2
      rw [simplicialUndercategoryVertexEquiv_postcomp]
      exact hColImg
    have hPointedRightFib : IsRightFibration (SSet.opFunctor.map pointedSpacesProjection.{u}) :=
      (isRightFibration_iff_rightFibrations _).2
        ((leftFibrations_iff_op_rightFibrations _).1 leftFibrations_pointedSpacesProjection)
    have hPointedFiltered :
        IsKappaFiltered (simplicialUndercategory onePointSpaceVertex.{u}).op κ := by
      have hpt : onePointSpaceVertex.{u} = SSet.const (SSet.yonedaEquiv onePointSpaceVertex.{u}) :=
        (Equiv.symm_apply_apply SSet.yonedaEquiv onePointSpaceVertex.{u}).symm.trans
          (SSet.yonedaEquiv_symm_zero _)
      rw [hpt]
      exact isKappaFiltered_op_pointUndercategory hC.isRegular _
    have hPbFiltered : IsKappaFiltered
        (pullback g (SSet.opFunctor.map pointedSpacesProjection.{u})) κ :=
      hgRightExact.2.2.2 _ hPointedRightFib hPointedFiltered
    let : SSet.opFunctor.{u + 1}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    let sq := (IsPullback.of_hasPullback pointedSpacesProjection.{u} f).map SSet.opFunctor
    let eIso : (pullback pointedSpacesProjection.{u} f).op ≅
        pullback g (SSet.opFunctor.map pointedSpacesProjection.{u}) :=
      sq.isoPullback ≪≫ pullbackSymmetry _ _
    exact (isKappaFiltered_iff_of_iso eIso κ).2 hPbFiltered

end

end HigherToposTheory
