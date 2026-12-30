module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftClient
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import HigherToposTheory.Chapter4.ParametrizedFatUndercategory
import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryProjection
import HigherToposTheory.Chapter4.FatOvercategory
import HigherToposTheory.Chapter3.BicartesianDualClassification
import HigherToposTheory.Chapter6.ToposFibrations

/-!
# The one-face of the shifted relative slice in HTT 6.3.5.13 (b″)

For HTT Theorem 6.3.5.13 groupoid case `(b″)` (April 9, 2017, printed pp. 625–626),
this module identifies the one-face `pullback (proj q b β) SSet.ι₁` of the
relative slice `ShiftSlice`:

1. Over every vertex `j : Δ[0] ⟶ Base`, the fiber of the one-face is identified
   via `ShiftSlice.sliceFiber` with the fat overcategory `(q_j)^{/U(j)}` over the
   actual value `U(j)` of the section `U` in the fiber `q_j = pullback q j`,
   preserving the map over `q` (to `q_j` and `Δ[0]`) and the forgetful leg to `Z`.
2. Globally over the base, `ParametrizedFatUndercategory.baseChangeIso` along `ι₁`
   identifies the entire one-face with the relative slice of `q` at `U`, retaining
   both the projection leg to the base and the forgetful leg to `Z`.

The terminal shift orientation follows Keima Akasaka (`@Yonoha`), Hub #4060
comment 8021263839.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSlice

open ParametrizedFatUndercategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

section RelativeFatJoinLeft

variable {S : SSet.{u}}

private def pairsMapLeft {X X' : Over S} (f : X ⟶ X') (Y : Over S) :
    RelativeFatJoin.pairs X Y ⟶ RelativeFatJoin.pairs X' Y :=
  pullback.lift (RelativeFatJoin.first X Y ≫ f.left) (RelativeFatJoin.second X Y) (by
    rw [Category.assoc, Over.w f]
    exact pullback.condition)

@[reassoc (attr := simp)]
private theorem pairsMapLeft_first {X X' : Over S} (f : X ⟶ X') (Y : Over S) :
    pairsMapLeft f Y ≫ RelativeFatJoin.first X' Y = RelativeFatJoin.first X Y ≫ f.left :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem pairsMapLeft_second {X X' : Over S} (f : X ⟶ X') (Y : Over S) :
    pairsMapLeft f Y ≫ RelativeFatJoin.second X' Y = RelativeFatJoin.second X Y :=
  pullback.lift_snd _ _ _

private def cylinderMapLeft {X X' : Over S} (f : X ⟶ X') (Y : Over S) :
    RelativeFatJoin.cylinderOver X Y ⟶ RelativeFatJoin.cylinderOver X' Y :=
  Over.homMk (pairsMapLeft f Y ▷ Δ[1]) (by
    change (pairsMapLeft f Y ▷ Δ[1]) ≫ fst _ _ ≫ RelativeFatJoin.first X' Y ≫ X'.hom =
      fst _ _ ≫ RelativeFatJoin.first X Y ≫ X.hom
    simp [Over.w f])

@[simp]
private theorem cylinderMapLeft_left {X X' : Over S} (f : X ⟶ X') (Y : Over S) :
    (cylinderMapLeft f Y).left = pairsMapLeft f Y ▷ Δ[1] := rfl

private def mapLeft {X X' : Over S} (f : X ⟶ X') (Y : Over S) :
    RelativeFatJoin.obj X Y ⟶ RelativeFatJoin.obj X' Y :=
  RelativeFatJoin.descOver X Y
    (f ≫ RelativeFatJoin.inlOver X' Y)
    (cylinderMapLeft f Y ≫ RelativeFatJoin.middleOver X' Y)
    (RelativeFatJoin.inrOver X' Y)
    (by simp [SSet.ι₀_comp_assoc, RelativeFatJoin.ι₀_middle])
    (by simp [SSet.ι₁_comp_assoc, RelativeFatJoin.ι₁_middle])

@[reassoc (attr := simp)]
private theorem inlOver_mapLeft {X X' : Over S} (f : X ⟶ X') (Y : Over S) :
    RelativeFatJoin.inlOver X Y ≫ mapLeft f Y = f ≫ RelativeFatJoin.inlOver X' Y := by
  unfold mapLeft
  exact RelativeFatJoin.inlOver_descOver X Y _ _ _ _ _

@[reassoc (attr := simp)]
private theorem middleOver_mapLeft {X X' : Over S} (f : X ⟶ X') (Y : Over S) :
    RelativeFatJoin.middleOver X Y ≫ mapLeft f Y =
      cylinderMapLeft f Y ≫ RelativeFatJoin.middleOver X' Y := by
  unfold mapLeft
  exact RelativeFatJoin.middleOver_descOver X Y _ _ _ _ _

@[reassoc (attr := simp)]
private theorem inrOver_mapLeft {X X' : Over S} (f : X ⟶ X') (Y : Over S) :
    RelativeFatJoin.inrOver X Y ≫ mapLeft f Y = RelativeFatJoin.inrOver X' Y := by
  unfold mapLeft
  exact RelativeFatJoin.inrOver_descOver X Y _ _ _ _ _

private theorem mapLeft_id (X Y : Over S) : mapLeft (𝟙 X) Y = 𝟙 (RelativeFatJoin.obj X Y) := by
  apply RelativeFatJoin.hom_ext_over
  · simp
  · rw [middleOver_mapLeft, Category.comp_id]
    suffices cylinderMapLeft (𝟙 X) Y = 𝟙 _ by rw [this, Category.id_comp]
    apply Over.OverMorphism.ext
    change pairsMapLeft (𝟙 X) Y ▷ Δ[1] = 𝟙 _
    have hp : pairsMapLeft (𝟙 X) Y = 𝟙 _ := by
      apply pullback.hom_ext <;> simp [RelativeFatJoin.first, RelativeFatJoin.second]
    rw [hp, id_whiskerRight]
  · simp

private theorem mapLeft_comp {X X' X'' : Over S} (f : X ⟶ X') (g : X' ⟶ X'') (Y : Over S) :
    mapLeft (f ≫ g) Y = mapLeft f Y ≫ mapLeft g Y := by
  apply RelativeFatJoin.hom_ext_over
  · simp
  · rw [middleOver_mapLeft, middleOver_mapLeft_assoc, middleOver_mapLeft, ← Category.assoc]
    congr 1
    apply Over.OverMorphism.ext
    change pairsMapLeft (f ≫ g) Y ▷ Δ[1] = (pairsMapLeft f Y ▷ Δ[1]) ≫ (pairsMapLeft g Y ▷ Δ[1])
    rw [← comp_whiskerRight]
    congr 1
    apply pullback.hom_ext <;> simp [RelativeFatJoin.first, RelativeFatJoin.second]
  · simp

@[reassoc]
private theorem mapLeft_mapRight {X X' Y Y' : Over S} (f : X ⟶ X') (g : Y ⟶ Y') :
    mapLeft f Y ≫ RelativeFatJoin.mapRight X' Y g =
      RelativeFatJoin.mapRight X Y g ≫ mapLeft f Y' := by
  apply RelativeFatJoin.hom_ext_over
  · simp
  · rw [middleOver_mapLeft_assoc, RelativeFatJoin.middleOver_mapRight,
      RelativeFatJoin.middleOver_mapRight_assoc, middleOver_mapLeft,
      ← Category.assoc, ← Category.assoc]
    congr 1
    apply Over.OverMorphism.ext
    change (pairsMapLeft f Y ▷ Δ[1]) ≫ (RelativeFatJoin.pairsMapRight X' Y g ▷ Δ[1]) =
      (RelativeFatJoin.pairsMapRight X Y g ▷ Δ[1]) ≫ (pairsMapLeft f Y' ▷ Δ[1])
    rw [← comp_whiskerRight, ← comp_whiskerRight]
    congr 1
    apply pullback.hom_ext <;> simp [RelativeFatJoin.first, RelativeFatJoin.second]
  · simp

private def objChange {K₁ K₂ Y₁ Y₂ : Over S} (p₁ : K₁ ⟶ Y₁) {p₂ : K₂ ⟶ Y₂}
    (i : K₂ ⟶ K₁) (e : Y₁ ⟶ Y₂) (h : i ≫ p₁ ≫ e = p₂) :
    obj p₁ ⟶ obj p₂ :=
  (homEquiv p₂ (obj p₁)).symm
    ⟨mapLeft i (obj p₁) ≫ extend p₁ (𝟙 (obj p₁)) ≫ e, by
      rw [inlOver_mapLeft_assoc, inl_extend_assoc, h]⟩

private theorem extend_objChange {K₁ K₂ Y₁ Y₂ A : Over S} (p₁ : K₁ ⟶ Y₁) {p₂ : K₂ ⟶ Y₂}
    (i : K₂ ⟶ K₁) (e : Y₁ ⟶ Y₂) (h : i ≫ p₁ ≫ e = p₂) (a : A ⟶ obj p₁) :
    extend p₂ (a ≫ objChange p₁ i e h) = mapLeft i A ≫ extend p₁ a ≫ e := by
  rw [extend_naturality]
  have h1 : extend p₂ (objChange p₁ i e h) = mapLeft i (obj p₁) ≫ extend p₁ (𝟙 (obj p₁)) ≫ e := by
    rw [← homEquiv_apply_val]
    exact congrArg Subtype.val ((homEquiv p₂ (obj p₁)).apply_symm_apply _)
  rw [h1, ← Category.assoc, ← mapLeft_mapRight, Category.assoc, ← Category.assoc (RelativeFatJoin.mapRight _ _ _),
    ← extend_naturality, Category.comp_id]

@[reassoc]
private theorem objChange_projection {K₁ K₂ Y₁ Y₂ : Over S} (p₁ : K₁ ⟶ Y₁) {p₂ : K₂ ⟶ Y₂}
    (i : K₂ ⟶ K₁) (e : Y₁ ⟶ Y₂) (h : i ≫ p₁ ≫ e = p₂) :
    objChange p₁ i e h ≫ projection p₂ = projection p₁ ≫ e := by
  have hr := inr_extend p₂ (𝟙 (obj p₁) ≫ objChange p₁ i e h)
  rw [extend_objChange, Category.id_comp] at hr
  rw [← hr, inrOver_mapLeft_assoc, inr_extend_assoc, Category.id_comp]

private theorem objChange_id {K Y : Over S} (p : K ⟶ Y) :
    objChange p (𝟙 K) (𝟙 Y) (by simp) = 𝟙 (obj p) := by
  apply (homEquiv p (obj p)).injective
  apply Subtype.ext
  have h := extend_objChange (p₂ := p) p (𝟙 K) (𝟙 Y) (by simp) (𝟙 (obj p))
  simp only [Category.id_comp, Category.comp_id, mapLeft_id] at h
  simpa [homEquiv_apply_val] using h

private theorem objChange_comp {K₁ K₂ K₃ Y₁ Y₂ Y₃ : Over S}
    (p₁ : K₁ ⟶ Y₁) {p₂ : K₂ ⟶ Y₂} {p₃ : K₃ ⟶ Y₃}
    (i : K₂ ⟶ K₁) (e : Y₁ ⟶ Y₂) (h : i ≫ p₁ ≫ e = p₂)
    (j : K₃ ⟶ K₂) (e' : Y₂ ⟶ Y₃) (h' : j ≫ p₂ ≫ e' = p₃) :
    objChange p₁ i e h ≫ objChange p₂ j e' h' =
      objChange p₁ (j ≫ i) (e ≫ e') (by simpa only [← h, Category.assoc] using h') := by
  apply (homEquiv p₃ (obj p₁)).injective
  apply Subtype.ext
  simp only [homEquiv_apply_val]
  have h1 := extend_objChange p₂ j e' h' (objChange p₁ i e h)
  have h2 := extend_objChange p₁ i e h (𝟙 (obj p₁))
  have h3 := extend_objChange p₁ (j ≫ i) (e ≫ e')
    (by simpa only [← h, Category.assoc] using h') (𝟙 (obj p₁))
  rw [Category.id_comp] at h2 h3
  rw [h1, h2, h3, mapLeft_comp, Category.assoc, Category.assoc, Category.assoc]

private def objIsoOfDiagramIso {K₁ K₂ Y₁ Y₂ : Over S} (p₁ : K₁ ⟶ Y₁)
    (i : K₂ ≅ K₁) (e : Y₁ ≅ Y₂) {p₂ : K₂ ⟶ Y₂} (h : i.hom ≫ p₁ ≫ e.hom = p₂) :
    obj p₁ ≅ obj p₂ where
  hom := objChange p₁ i.hom e.hom h
  inv := objChange p₂ i.inv e.inv (by
    rw [← h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id])
  hom_inv_id := by
    rw [objChange_comp]
    simpa only [Iso.inv_hom_id, Iso.hom_inv_id] using objChange_id p₁
  inv_hom_id := by
    rw [objChange_comp]
    simpa only [Iso.hom_inv_id, Iso.inv_hom_id] using objChange_id p₂

@[reassoc]
private theorem objIsoOfDiagramIso_hom_projection {K₁ K₂ Y₁ Y₂ : Over S} (p₁ : K₁ ⟶ Y₁)
    (i : K₂ ≅ K₁) (e : Y₁ ≅ Y₂) {p₂ : K₂ ⟶ Y₂} (h : i.hom ≫ p₁ ≫ e.hom = p₂) :
    (objIsoOfDiagramIso p₁ i e h).hom ≫ projection p₂ = projection p₁ ≫ e.hom :=
  objChange_projection p₁ i.hom e.hom h

end RelativeFatJoinLeft

section GeneralOneFace

variable {I Z : SSet.{u}} (q : Z ⟶ I) (b : I ⊗ Δ[1] ⟶ I)
  (β : Over.mk (𝟙 (I ⊗ Δ[1])) ⟶ Over.mk (pullback.snd q b))

/-- The one-face of the shifted relative slice over `I ⊗ Δ[1]`. -/
private abbrev oneFace := pullback (proj q b β) (SSet.ι₁ : I ⟶ I ⊗ Δ[1])

/-- The structure projection of the one-face to the base `I`. -/
private abbrev oneProjection := pullback.snd (proj q b β) (SSet.ι₁ : I ⟶ I ⊗ Δ[1])

/-- The forgetful leg from the one-face to the total space `Z`. -/
private def oneForget : oneFace q b β ⟶ Z :=
  pullback.fst (proj q b β) SSet.ι₁ ≫ forget q b β ≫ pullback.fst q b

private theorem oneForget_over (hb₁ : (SSet.ι₁ : I ⟶ I ⊗ Δ[1]) ≫ b = 𝟙 I) :
    oneForget q b β ≫ q = oneProjection q b β := by
  unfold oneForget oneProjection
  rw [Category.assoc, Category.assoc, forget_leg, ← Category.assoc,
    pullback.condition, Category.assoc, hb₁, Category.comp_id]

/-- The induced map on strict fibers over `j : Δ[0] ⟶ I` from the one-face fiber to `q_j`. -/
private def oneForgetAt (hb₁ : (SSet.ι₁ : I ⟶ I ⊗ Δ[1]) ≫ b = 𝟙 I) (j : Δ[0] ⟶ I) :
    pullback (oneProjection q b β) j ⟶ pullback q j :=
  pullback.lift
    (pullback.fst (oneProjection q b β) j ≫ oneForget q b β)
    (pullback.snd (oneProjection q b β) j)
    (by rw [Category.assoc, oneForget_over q b β hb₁, pullback.condition])

@[reassoc (attr := simp)]
private theorem oneForgetAt_fst (hb₁ : (SSet.ι₁ : I ⟶ I ⊗ Δ[1]) ≫ b = 𝟙 I) (j : Δ[0] ⟶ I) :
    oneForgetAt q b β hb₁ j ≫ pullback.fst q j =
      pullback.fst (oneProjection q b β) j ≫ oneForget q b β :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem oneForgetAt_snd (hb₁ : (SSet.ι₁ : I ⟶ I ⊗ Δ[1]) ≫ b = 𝟙 I) (j : Δ[0] ⟶ I) :
    oneForgetAt q b β hb₁ j ≫ pullback.snd q j = pullback.snd (oneProjection q b β) j :=
  pullback.lift_snd _ _ _

/-- The actual value `u(j)` of a section `u : I ⟶ Z` inside the fiber `q_j = pullback q j`. -/
private def sectionValue (u : I ⟶ Z) (hu : u ≫ q = 𝟙 I) (j : Δ[0] ⟶ I) :
    (Δ[0] : SSet.{u}) ⟶ pullback q j :=
  pullback.lift (j ≫ u) (𝟙 Δ[0]) (by rw [Category.assoc, hu, Category.comp_id, Category.id_comp])

@[reassoc (attr := simp)]
private theorem sectionValue_fst (u : I ⟶ Z) (hu : u ≫ q = 𝟙 I) (j : Δ[0] ⟶ I) :
    sectionValue q u hu j ≫ pullback.fst q j = j ≫ u :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem sectionValue_snd (u : I ⟶ Z) (hu : u ≫ q = 𝟙 I) (j : Δ[0] ⟶ I) :
    sectionValue q u hu j ≫ pullback.snd q j = 𝟙 Δ[0] :=
  pullback.lift_snd _ _ _

/-- Over every `j : Δ[0] ⟶ I`, the one-face fiber of `ShiftSlice` is the fat slice
`(q_j)^{/u(j)}` over the actual value `u(j)` in `q_j`, preserving both the pullback
over `q` and the forgetful leg into `Z`. -/
private theorem oneFiber (u : I ⟶ Z) (hb₁ : (SSet.ι₁ : I ⟶ I ⊗ Δ[1]) ≫ b = 𝟙 I)
    (hu : u ≫ q = 𝟙 I) (hβ₁ : SSet.ι₁ ≫ β.left ≫ pullback.fst q b = u) (j : Δ[0] ⟶ I) :
    let x := sectionValue q u hu j
    let p := fatOvercategoryProjection x
    ∃ k : fatOvercategory x ⟶ oneFace q b β,
      IsPullback k (p ≫ pullback.snd q j) (oneProjection q b β) j ∧
      k ≫ oneForget q b β = p ≫ pullback.fst q j := by
  let s : (Δ[0] : SSet.{u}) ⟶ I ⊗ Δ[1] := j ≫ SSet.ι₁
  let d : pullback q j ⟶ Δ[0] := pullback.snd q j
  have hsb : s ≫ b = j := by
    change (j ≫ SSet.ι₁) ≫ b = j
    rw [Category.assoc, hb₁, Category.comp_id]
  let a : pullback q j ⟶ pullback q b :=
    pullback.lift (pullback.fst q j) (d ≫ s) (by rw [pullback.condition, Category.assoc, hsb])
  have pb : IsPullback a d (pullback.snd q b) s := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback q b)
    rw [show a ≫ pullback.fst q b = pullback.fst q j from pullback.lift_fst _ _ _, hsb]
    exact IsPullback.of_hasPullback q j
  have hx : sectionValue q u hu j ≫ a = s ≫ β.left := by
    apply pullback.hom_ext
    · unfold a s
      rw [Category.assoc, pullback.lift_fst, sectionValue_fst, Category.assoc, Category.assoc, hβ₁]
    · rw [Category.assoc, pb.w, Category.assoc,
        show β.left ≫ pullback.snd q b = 𝟙 _ from Over.w β,
        ← Category.assoc, sectionValue_snd, Category.id_comp]
      exact (Category.comp_id s).symm
  obtain ⟨m, hm, hw⟩ := sliceFiber q b β s a d (sectionValue q u hu j) pb hx
  intro x p
  let k : fatOvercategory x ⟶ oneFace q b β :=
    pullback.lift m (p ≫ d ≫ j) (f := proj q b β) (g := SSet.ι₁)
      (by rw [hm.w, Category.assoc, Category.assoc, Category.assoc])
  refine ⟨k, ?_, ?_⟩
  · refine IsPullback.of_right ?_ (by unfold k; rw [pullback.lift_snd, Category.assoc])
      (IsPullback.of_hasPullback (proj q b β) SSet.ι₁)
    unfold k
    rw [pullback.lift_fst]
    exact hm
  · unfold oneForget k
    rw [← Category.assoc, pullback.lift_fst, ← Category.assoc, hw, Category.assoc,
      show a ≫ pullback.fst q b = pullback.fst q j from pullback.lift_fst _ _ _]

/-- Strict-fiber isomorphism over every `j : Δ[0] ⟶ I` identifying the one-face fiber
with `(q_j)^{/u(j)}` while preserving the map to `q_j`, the projection to `Δ[0]`, and
the forgetful leg to `Z`. -/
private theorem oneFiberIso (u : I ⟶ Z) (hb₁ : (SSet.ι₁ : I ⟶ I ⊗ Δ[1]) ≫ b = 𝟙 I)
    (hu : u ≫ q = 𝟙 I) (hβ₁ : SSet.ι₁ ≫ β.left ≫ pullback.fst q b = u) (j : Δ[0] ⟶ I) :
    let x := sectionValue q u hu j
    ∃ e : fatOvercategory x ≅ pullback (oneProjection q b β) j,
      e.hom ≫ oneForgetAt q b β hb₁ j = fatOvercategoryProjection x ∧
      e.hom ≫ pullback.snd (oneProjection q b β) j =
        fatOvercategoryProjection x ≫ pullback.snd q j ∧
      e.hom ≫ pullback.fst (oneProjection q b β) j ≫ oneForget q b β =
        fatOvercategoryProjection x ≫ pullback.fst q j := by
  obtain ⟨k, hk, hleg⟩ := oneFiber q b β u hb₁ hu hβ₁ j
  refine ⟨hk.isoPullback, ?_, hk.isoPullback_hom_snd, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, oneForgetAt_fst, IsPullback.isoPullback_hom_fst_assoc, hleg]
    · rw [Category.assoc, oneForgetAt_snd, hk.isoPullback_hom_snd]
  · rw [IsPullback.isoPullback_hom_fst_assoc, hleg]

/-- The dualized section of `q` at `u : I ⟶ Z`, used to form the relative fat slice of `q` at `u`. -/
private def dualSectionOf (u : I ⟶ Z) (hu : u ≫ q = 𝟙 I) :
    Over.mk (𝟙 I.op) ⟶ Over.mk (opFunctor.map q) :=
  Over.homMk (opFunctor.map u) (by
    change opFunctor.map u ≫ opFunctor.map q = 𝟙 I.op
    rw [← Functor.map_comp, hu, opFunctor.map_id])

/-- The relative fat slice of `q : Z ⟶ I` at a section `u : I ⟶ Z`. -/
private abbrev relSlice (u : I ⟶ Z) (hu : u ≫ q = 𝟙 I) :=
  (obj (dualSectionOf q u hu)).left.op

/-- The projection of the relative slice of `q` at `u` down to `I`. -/
private def relSliceProj (u : I ⟶ Z) (hu : u ≫ q = 𝟙 I) : relSlice q u hu ⟶ I :=
  opFunctor.map (obj (dualSectionOf q u hu)).hom ≫ (opFunctorCompOpFunctorIso.app I).hom

/-- The forgetful leg of the relative slice of `q` at `u` into `Z`. -/
private def relSliceForget (u : I ⟶ Z) (hu : u ≫ q = 𝟙 I) : relSlice q u hu ⟶ Z :=
  opFunctor.map (projection (dualSectionOf q u hu)).left ≫ (opFunctorCompOpFunctorIso.app Z).hom

private theorem relSliceForget_over (u : I ⟶ Z) (hu : u ≫ q = 𝟙 I) :
    relSliceForget q u hu ≫ q = relSliceProj q u hu := by
  unfold relSliceForget relSliceProj
  have nat : opFunctor.map (opFunctor.map q) ≫ (opFunctorCompOpFunctorIso.app I).hom =
      (opFunctorCompOpFunctorIso.app Z).hom ≫ q :=
    opFunctorCompOpFunctorIso.hom.naturality q
  rw [Category.assoc, ← nat, ← Category.assoc, ← Functor.map_comp]
  have w : (projection (dualSectionOf q u hu)).left ≫ opFunctor.map q =
      (obj (dualSectionOf q u hu)).hom := Over.w _
  rw [w]

private theorem oneProjection_cocartesian (hq : IsCocartesianFibration q) :
    IsCocartesianFibration (oneProjection q b β) :=
  isCocartesianFibration_of_isPullback
    (IsPullback.of_hasPullback (proj q b β) (SSet.ι₁ : I ⟶ I ⊗ Δ[1]))
    (cocartesian q b β hq)

private theorem relSlice_cocartesian (hq : IsCocartesianFibration q)
    (u : I ⟶ Z) (hu : u ≫ q = 𝟙 I) :
    IsCocartesianFibration (relSliceProj q u hu) := by
  have h := isCartesianFibration_structureMap (K := Over.mk (𝟙 I.op))
    (X := Over.mk (opFunctor.map q))
    (isCartesianFibration_of_isIso (opFunctor.map (𝟙 I.op)))
    (dualSectionOf q u hu) hq
  let r := (obj (dualSectionOf q u hu)).hom
  change IsCartesianFibration (opFunctor.map (relSliceProj q u hu))
  rw [relSliceProj, Functor.map_comp]
  have pb : IsPullback (opFunctorCompOpFunctorIso.app _).hom
      (opFunctor.map (opFunctor.map r)) r (opFunctorCompOpFunctorIso.app _).hom :=
    IsPullback.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.hom.naturality r).symm⟩
  exact isCartesianFibration_comp (isCartesianFibration_of_isPullback pb h)
    (isCartesianFibration_of_isIso _)

private def oneFaceOpIso :
    ((Over.pullback (opFunctor.map (SSet.ι₁ : I ⟶ I ⊗ Δ[1]))).obj
      (obj (dualSection q b β))).left.op ≅ oneFace q b β := by
  let p := dualSection q b β
  let g := opFunctor.map (SSet.ι₁ : I ⟶ I ⊗ Δ[1])
  let e := opFunctorCompOpFunctorIso
  have pbOp : IsPullback (opFunctor.map (pullback.fst (obj p).hom g))
      (opFunctor.map (pullback.snd (obj p).hom g))
      (opFunctor.map (obj p).hom) (opFunctor.map g) :=
    SSet.opEquivalence.{u}.functor.map_isPullback (IsPullback.of_hasPullback (obj p).hom g)
  have pb : IsPullback (opFunctor.map (pullback.fst (obj p).hom g))
      (opFunctor.map (pullback.snd (obj p).hom g) ≫ (e.app I).hom)
      (proj q b β) (SSet.ι₁ : I ⟶ I ⊗ Δ[1]) :=
    pbOp.of_iso (Iso.refl _) (Iso.refl _) (e.app I) (e.app (I ⊗ Δ[1]))
      (by simp) (by simp) (by simp [proj, p, e]) ((e.hom.naturality SSet.ι₁).symm)
  exact pb.isoPullback

@[reassoc]
private theorem oneFaceOpIso_hom_fst :
    (oneFaceOpIso q b β).hom ≫ pullback.fst (proj q b β) SSet.ι₁ =
      opFunctor.map (pullback.fst (obj (dualSection q b β)).hom (opFunctor.map SSet.ι₁)) :=
  IsPullback.isoPullback_hom_fst _

@[reassoc]
private theorem oneFaceOpIso_hom_snd :
    (oneFaceOpIso q b β).hom ≫ oneProjection q b β =
      opFunctor.map (pullback.snd (obj (dualSection q b β)).hom (opFunctor.map SSet.ι₁)) ≫
        (opFunctorCompOpFunctorIso.app I).hom :=
  IsPullback.isoPullback_hom_snd _

/-- Dual-side base-change isomorphism identifying the pullback of `obj (dualSection q b β)`
along `opFunctor.map ι₁` with `obj (dualSectionOf q u hu)` in `Over I.op`, via
`ParametrizedFatUndercategory.baseChangeIso`. -/
private def dualOneFaceIso (u : I ⟶ Z) (hb₁ : (SSet.ι₁ : I ⟶ I ⊗ Δ[1]) ≫ b = 𝟙 I)
    (hu : u ≫ q = 𝟙 I) (hβ₁ : SSet.ι₁ ≫ β.left ≫ pullback.fst q b = u) :
    (Over.pullback (opFunctor.map (SSet.ι₁ : I ⟶ I ⊗ Δ[1]))).obj (obj (dualSection q b β)) ≅
      obj (dualSectionOf q u hu) := by
  let p := dualSection q b β
  let g := opFunctor.map (SSet.ι₁ : I ⟶ I ⊗ Δ[1])
  let R := Over.pullback g
  let srcIso : Over.mk (𝟙 I.op) ≅ R.obj (Over.mk (𝟙 (I ⊗ Δ[1]).op)) :=
    Over.isoMk
      { hom := pullback.lift g (𝟙 I.op) (by simp)
        inv := pullback.snd (𝟙 (I ⊗ Δ[1]).op) g
        hom_inv_id := pullback.lift_snd _ _ _
        inv_hom_id := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
            simpa using (pullback.condition (f := 𝟙 (I ⊗ Δ[1]).op) (g := g)).symm
          · rw [Category.assoc, pullback.lift_snd]
            simp }
      (pullback.lift_snd _ _ _)
  let a₁ : Z ⟶ pullback q b :=
    pullback.lift (𝟙 Z) (q ≫ SSet.ι₁) (by rw [Category.id_comp, Category.assoc, hb₁, Category.comp_id])
  have pb₁ : IsPullback a₁ q (pullback.snd q b) (SSet.ι₁ : I ⟶ I ⊗ Δ[1]) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback q b)
    rw [show a₁ ≫ pullback.fst q b = 𝟙 Z from pullback.lift_fst _ _ _, hb₁]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  have tgtPb : IsPullback (opFunctor.map a₁) (opFunctor.map q)
      (opFunctor.map (pullback.snd q b)) g :=
    SSet.opEquivalence.{u}.functor.map_isPullback pb₁
  let tgtIso : Over.mk (opFunctor.map q) ≅ R.obj (Over.mk (opFunctor.map (pullback.snd q b))) :=
    Over.isoMk tgtPb.isoPullback tgtPb.isoPullback_hom_snd
  have hu_a₁ : u ≫ a₁ = SSet.ι₁ ≫ β.left := by
    apply pullback.hom_ext
    · unfold a₁
      rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.assoc, hβ₁]
    · unfold a₁
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hu, Category.id_comp,
        Category.assoc, show β.left ≫ pullback.snd q b = 𝟙 _ from Over.w β]
      exact (Category.comp_id SSet.ι₁).symm
  have hw : srcIso.hom ≫ R.map p ≫ tgtIso.inv = dualSectionOf q u hu := by
    rw [← Category.assoc]
    apply (cancel_mono tgtIso.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp only [Over.comp_left, Category.assoc]
      change pullback.lift g (𝟙 I.op) _ ≫ pullback.lift (pullback.fst _ g ≫ opFunctor.map β.left) _ _ ≫
          pullback.fst _ g =
        opFunctor.map u ≫ tgtPb.isoPullback.hom ≫ pullback.fst _ g
      rw [pullback.lift_fst, pullback.lift_fst_assoc, IsPullback.isoPullback_hom_fst]
      change opFunctor.map SSet.ι₁ ≫ opFunctor.map β.left = opFunctor.map u ≫ opFunctor.map a₁
      rw [← Functor.map_comp, ← Functor.map_comp, hu_a₁]
    · have wl := Over.w (srcIso.hom ≫ R.map p)
      have wr := Over.w (dualSectionOf q u hu ≫ tgtIso.hom)
      exact wl.trans wr.symm
  exact baseChangeIso g p ≪≫ objIsoOfDiagramIso (R.map p) srcIso tgtIso.symm hw

private theorem dualOneFaceIso_hom_projection (u : I ⟶ Z)
    (hb₁ : (SSet.ι₁ : I ⟶ I ⊗ Δ[1]) ≫ b = 𝟙 I)
    (hu : u ≫ q = 𝟙 I) (hβ₁ : SSet.ι₁ ≫ β.left ≫ pullback.fst q b = u) :
    (dualOneFaceIso q b β u hb₁ hu hβ₁).hom.left ≫ (projection (dualSectionOf q u hu)).left =
      pullback.fst (obj (dualSection q b β)).hom (opFunctor.map SSet.ι₁) ≫
        (projection (dualSection q b β)).left ≫ opFunctor.map (pullback.fst q b) := by
  let p := dualSection q b β
  let g := opFunctor.map (SSet.ι₁ : I ⟶ I ⊗ Δ[1])
  let R := Over.pullback g
  let a₁ : Z ⟶ pullback q b :=
    pullback.lift (𝟙 Z) (q ≫ SSet.ι₁) (by rw [Category.id_comp, Category.assoc, hb₁, Category.comp_id])
  have ha₁_fst : a₁ ≫ pullback.fst q b = 𝟙 Z := pullback.lift_fst _ _ _
  have pb₁ : IsPullback a₁ q (pullback.snd q b) (SSet.ι₁ : I ⟶ I ⊗ Δ[1]) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback q b)
    rw [ha₁_fst, hb₁]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  have tgtPb : IsPullback (opFunctor.map a₁) (opFunctor.map q)
      (opFunctor.map (pullback.snd q b)) g :=
    SSet.opEquivalence.{u}.functor.map_isPullback pb₁
  have hproj : (dualOneFaceIso q b β u hb₁ hu hβ₁).hom.left ≫ (projection (dualSectionOf q u hu)).left =
      (R.map (projection p)).left ≫ tgtPb.isoPullback.inv := by
    have h1 : (dualOneFaceIso q b β u hb₁ hu hβ₁).hom ≫ projection (dualSectionOf q u hu) =
        R.map (projection p) ≫ (Over.isoMk tgtPb.isoPullback tgtPb.isoPullback_hom_snd).inv := by
      unfold dualOneFaceIso
      dsimp only [Iso.trans_hom]
      rw [Category.assoc, objIsoOfDiagramIso_hom_projection, baseChangeIso_projection_assoc]
      rfl
    simpa [Over.comp_left] using congrArg (·.left) h1
  have step : (dualOneFaceIso q b β u hb₁ hu hβ₁).hom.left ≫
      (projection (dualSectionOf q u hu)).left ≫ opFunctor.map a₁ =
      pullback.fst (obj p).hom g ≫ (projection p).left := by
    rw [← Category.assoc, hproj, Category.assoc, tgtPb.isoPullback_inv_fst]
    exact pullback.lift_fst _ _ _
  have := congrArg (· ≫ opFunctor.map (pullback.fst q b)) step
  simp only [Category.assoc] at this
  rw [← Functor.map_comp, ha₁_fst, opFunctor.map_id] at this
  change _ ≫ _ ≫ 𝟙 (Over.mk (opFunctor.map q)).left = _ at this
  rwa [Category.comp_id] at this

/-- Global identification of the whole one-face of `ShiftSlice` with the relative slice
of `q` at `u`, built via `ParametrizedFatUndercategory.baseChangeIso` over `ι₁`. -/
private def oneFaceIso (u : I ⟶ Z) (hb₁ : (SSet.ι₁ : I ⟶ I ⊗ Δ[1]) ≫ b = 𝟙 I)
    (hu : u ≫ q = 𝟙 I) (hβ₁ : SSet.ι₁ ≫ β.left ≫ pullback.fst q b = u) :
    oneFace q b β ≅ relSlice q u hu :=
  (oneFaceOpIso q b β).symm ≪≫
    opFunctor.mapIso ((Over.forget _).mapIso (dualOneFaceIso q b β u hb₁ hu hβ₁))

/-- `oneFaceIso` preserves the projection leg to the base `I` (equivalently over `q`). -/
@[reassoc]
private theorem oneFaceIso_proj (u : I ⟶ Z) (hb₁ : (SSet.ι₁ : I ⟶ I ⊗ Δ[1]) ≫ b = 𝟙 I)
    (hu : u ≫ q = 𝟙 I) (hβ₁ : SSet.ι₁ ≫ β.left ≫ pullback.fst q b = u) :
    (oneFaceIso q b β u hb₁ hu hβ₁).hom ≫ relSliceProj q u hu = oneProjection q b β := by
  unfold oneFaceIso relSliceProj
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Over.forget_map, Category.assoc]
  rw [← Functor.map_comp_assoc, Over.w (dualOneFaceIso q b β u hb₁ hu hβ₁).hom]
  change (oneFaceOpIso q b β).inv ≫
      opFunctor.map (pullback.snd (obj (dualSection q b β)).hom (opFunctor.map SSet.ι₁)) ≫
        (opFunctorCompOpFunctorIso.app I).hom = oneProjection q b β
  rw [← oneFaceOpIso_hom_snd, Iso.inv_hom_id_assoc]

/-- `oneFaceIso` preserves the forgetful leg into the total space `Z`. -/
@[reassoc]
private theorem oneFaceIso_forget (u : I ⟶ Z) (hb₁ : (SSet.ι₁ : I ⟶ I ⊗ Δ[1]) ≫ b = 𝟙 I)
    (hu : u ≫ q = 𝟙 I) (hβ₁ : SSet.ι₁ ≫ β.left ≫ pullback.fst q b = u) :
    (oneFaceIso q b β u hb₁ hu hβ₁).hom ≫ relSliceForget q u hu = oneForget q b β := by
  unfold oneFaceIso relSliceForget
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Over.forget_map, Category.assoc]
  rw [← Functor.map_comp_assoc, dualOneFaceIso_hom_projection, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  have nat : opFunctor.map (opFunctor.map (pullback.fst q b)) ≫
      (opFunctorCompOpFunctorIso.app Z).hom =
      (opFunctorCompOpFunctorIso.app (pullback q b)).hom ≫ pullback.fst q b :=
    opFunctorCompOpFunctorIso.hom.naturality (pullback.fst q b)
  change (oneFaceOpIso q b β).inv ≫
      opFunctor.map (pullback.fst (obj (dualSection q b β)).hom (opFunctor.map SSet.ι₁)) ≫
        opFunctor.map (projection (dualSection q b β)).left ≫
          opFunctor.map (opFunctor.map (pullback.fst q b)) ≫
            (opFunctorCompOpFunctorIso.app Z).hom = oneForget q b β
  rw [nat, ← oneFaceOpIso_hom_fst_assoc, Iso.inv_hom_id_assoc]
  rfl

/-- Transporting `oneFiber` along `oneFaceIso`, every fiber of `relSlice q u hu` over `j`
is identified with `(q_j)^{/u(j)}`, preserving both the pullback over `q` and the leg to `Z`. -/
private theorem relSliceFiber (u : I ⟶ Z) (hb₁ : (SSet.ι₁ : I ⟶ I ⊗ Δ[1]) ≫ b = 𝟙 I)
    (hu : u ≫ q = 𝟙 I) (hβ₁ : SSet.ι₁ ≫ β.left ≫ pullback.fst q b = u) (j : Δ[0] ⟶ I) :
    let x := sectionValue q u hu j
    let p := fatOvercategoryProjection x
    ∃ k : fatOvercategory x ⟶ relSlice q u hu,
      IsPullback k (p ≫ pullback.snd q j) (relSliceProj q u hu) j ∧
      k ≫ relSliceForget q u hu = p ≫ pullback.fst q j := by
  obtain ⟨k, hk, hleg⟩ := oneFiber q b β u hb₁ hu hβ₁ j
  refine ⟨k ≫ (oneFaceIso q b β u hb₁ hu hβ₁).hom, ?_, ?_⟩
  · exact hk.of_iso (Iso.refl _) (oneFaceIso q b β u hb₁ hu hβ₁) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp [oneFaceIso_proj]) (by simp)
  · rw [Category.assoc, oneFaceIso_forget, hleg]

end GeneralOneFace

end

end HigherToposTheory.ShiftSlice

namespace HigherToposTheory.ShiftSection

open PointwiseKanExtension BicartesianDualClassification

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem oneBase : (SSet.ι₁ : Base.{u} ⟶ Base.{u} ⊗ Δ[1]) ≫ baseCylinder.{u} = 𝟙 Base := by
  rw [baseCylinder, ← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint, target]

private theorem sectionMap_comp {Z : SSet.{u}} (q : Z ⟶ Base.{u})
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌) :
    sectionMap q U ≫ q = 𝟙 Base :=
  (strictSectionVertexEquiv q (𝟙 Base) U.val).property

/-- Given any shifted section `(β, h, U)` as produced by `ShiftClient.shiftedSlice`,
its one-face over every `j : Δ[0] ⟶ Base` is identified with the fat overcategory over
the actual value `U(j)` in `q_j = pullback q j`, preserving the map over `q` and the leg to `Z`. -/
private theorem oneFace_fiber_of_section {Z : SSet.{u}} (q : Z ⟶ Base.{u})
    (β : (Δ[1] : SSet.{u}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌)
    (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U)
    (j : Δ[0] ⟶ Base) :
    let x := ShiftSlice.sectionValue q (sectionMap q U) (sectionMap_comp q U) j
    let p := fatOvercategoryProjection x
    (∃ k : fatOvercategory x ⟶ ShiftSlice.oneFace q baseCylinder (lifted q β h),
      IsPullback k (p ≫ pullback.snd q j)
        (ShiftSlice.oneProjection q baseCylinder (lifted q β h)) j ∧
      k ≫ ShiftSlice.oneForget q baseCylinder (lifted q β h) = p ≫ pullback.fst q j) ∧
    (∃ e : fatOvercategory x ≅
        pullback (ShiftSlice.oneProjection q baseCylinder (lifted q β h)) j,
      e.hom ≫ ShiftSlice.oneForgetAt q baseCylinder (lifted q β h) oneBase j = p ∧
      e.hom ≫ pullback.snd (ShiftSlice.oneProjection q baseCylinder (lifted q β h)) j =
        p ≫ pullback.snd q j ∧
      e.hom ≫ pullback.fst (ShiftSlice.oneProjection q baseCylinder (lifted q β h)) j ≫
          ShiftSlice.oneForget q baseCylinder (lifted q β h) =
        p ≫ pullback.fst q j) :=
  ⟨ShiftSlice.oneFiber q baseCylinder (lifted q β h) (sectionMap q U)
      oneBase (sectionMap_comp q U) hU j,
   ShiftSlice.oneFiberIso q baseCylinder (lifted q β h) (sectionMap q U)
      oneBase (sectionMap_comp q U) hU j⟩

/-- Given any shifted section `(β, h, U)` as produced by `ShiftClient.shiftedSlice`,
the entire one-face of `ShiftSlice` is isomorphic to the relative slice of `q` at `U`,
retaining both the projection to `Base` and the forgetful leg to `Z`. -/
private def oneFace_iso_of_section {Z : SSet.{u}} (q : Z ⟶ Base.{u})
    (β : (Δ[1] : SSet.{u}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌)
    (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U) :
    ShiftSlice.oneFace q baseCylinder (lifted q β h) ≅
      ShiftSlice.relSlice q (sectionMap q U) (sectionMap_comp q U) :=
  ShiftSlice.oneFaceIso q baseCylinder (lifted q β h) (sectionMap q U)
    oneBase (sectionMap_comp q U) hU

private theorem oneFace_iso_of_section_proj {Z : SSet.{u}} (q : Z ⟶ Base.{u})
    (β : (Δ[1] : SSet.{u}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌)
    (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U) :
    (oneFace_iso_of_section q β h U hU).hom ≫
        ShiftSlice.relSliceProj q (sectionMap q U) (sectionMap_comp q U) =
      ShiftSlice.oneProjection q baseCylinder (lifted q β h) :=
  ShiftSlice.oneFaceIso_proj q baseCylinder (lifted q β h) (sectionMap q U)
    oneBase (sectionMap_comp q U) hU

private theorem oneFace_iso_of_section_forget {Z : SSet.{u}} (q : Z ⟶ Base.{u})
    (β : (Δ[1] : SSet.{u}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌)
    (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U) :
    (oneFace_iso_of_section q β h U hU).hom ≫
        ShiftSlice.relSliceForget q (sectionMap q U) (sectionMap_comp q U) =
      ShiftSlice.oneForget q baseCylinder (lifted q β h) :=
  ShiftSlice.oneFaceIso_forget q baseCylinder (lifted q β h) (sectionMap q U)
    oneBase (sectionMap_comp q U) hU

private theorem relSlice_fiber_of_section {Z : SSet.{u}} (q : Z ⟶ Base.{u})
    (β : (Δ[1] : SSet.{u}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌)
    (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U)
    (j : Δ[0] ⟶ Base) :
    let x := ShiftSlice.sectionValue q (sectionMap q U) (sectionMap_comp q U) j
    let p := fatOvercategoryProjection x
    ∃ k : fatOvercategory x ⟶ ShiftSlice.relSlice q (sectionMap q U) (sectionMap_comp q U),
      IsPullback k (p ≫ pullback.snd q j)
        (ShiftSlice.relSliceProj q (sectionMap q U) (sectionMap_comp q U)) j ∧
      k ≫ ShiftSlice.relSliceForget q (sectionMap q U) (sectionMap_comp q U) =
        p ≫ pullback.fst q j :=
  ShiftSlice.relSliceFiber q baseCylinder (lifted q β h) (sectionMap q U)
    oneBase (sectionMap_comp q U) hU j

/-- Combined statement for the section produced by `ShiftClient.shiftedSlice`:
retains all outputs of `shiftedSlice`, identifies every fiber of the one-face over
`j : Δ[0] ⟶ Base` with the slice `(q_j)^{/U(j)}` over the actual value `U(j)` (preserving
the map over `q` and the leg to `Z`), and identifies the entire one-face with the
relative slice of `q` at `U` via `baseChangeIso` over `ι₁` (retaining both legs). -/
private theorem shiftedSlice_oneFace
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (hX : IsGroupoidObject (X ≫ rTopEt.{u}.ι))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (one : {s : (cartesianSections q : SSet.{u + 2}) _⦋0⦌ //
      IsFinal (cartesianSections q : SSet.{u + 2}) s})
    (hpoint : ∀ j : Δ[0] ⟶ Base, ∃ y : (pullback q j) _⦋0⦌, IsFinal _ y ∧
      (SSet.const y : Δ[0] ⟶ _) ≫ pullback.fst q j = j ≫ sectionMap q one.val)
    (hBC : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ Base,
      IsLimitDiagram (arrowCoherentSquare (e ≫ curry (β₀ ≫ X ≫ rTopEt.{u}.ι))) →
        BaseChange q e) :
    ∃ (β : (Δ[1] : SSet.{u + 2}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
      (U : (cartesianSections q : SSet.{u + 2}) _⦋0⦌),
      Vertical q β ∧
      IsCocartesianFibration (ShiftSlice.proj q baseCylinder (lifted q β h)) ∧
      (∀ i : Δ[0] ⟶ Base, categoricalEquivalences
        (ShiftSlice.zeroForgetAt q baseCylinder (lifted q β h) shift zeroBase i)) ∧
      SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U ∧
      (∀ j : Δ[0] ⟶ Base,
        let x := ShiftSlice.sectionValue q (sectionMap q U) (sectionMap_comp q U) j
        let p := fatOvercategoryProjection x
        (∃ k : fatOvercategory x ⟶ ShiftSlice.oneFace q baseCylinder (lifted q β h),
          IsPullback k (p ≫ pullback.snd q j)
            (ShiftSlice.oneProjection q baseCylinder (lifted q β h)) j ∧
          k ≫ ShiftSlice.oneForget q baseCylinder (lifted q β h) = p ≫ pullback.fst q j) ∧
        (∃ e : fatOvercategory x ≅
            pullback (ShiftSlice.oneProjection q baseCylinder (lifted q β h)) j,
          e.hom ≫ ShiftSlice.oneForgetAt q baseCylinder (lifted q β h) oneBase j = p ∧
          e.hom ≫ pullback.snd (ShiftSlice.oneProjection q baseCylinder (lifted q β h)) j =
            p ≫ pullback.snd q j ∧
          e.hom ≫ pullback.fst (ShiftSlice.oneProjection q baseCylinder (lifted q β h)) j ≫
              ShiftSlice.oneForget q baseCylinder (lifted q β h) =
            p ≫ pullback.fst q j)) ∧
      (∃ iso : ShiftSlice.oneFace q baseCylinder (lifted q β h) ≅
          ShiftSlice.relSlice q (sectionMap q U) (sectionMap_comp q U),
        iso.hom ≫ ShiftSlice.relSliceProj q (sectionMap q U) (sectionMap_comp q U) =
          ShiftSlice.oneProjection q baseCylinder (lifted q β h) ∧
        iso.hom ≫ ShiftSlice.relSliceForget q (sectionMap q U) (sectionMap_comp q U) =
          ShiftSlice.oneForget q baseCylinder (lifted q β h) ∧
        IsCocartesianFibration (ShiftSlice.relSliceProj q (sectionMap q U) (sectionMap_comp q U))) := by
  obtain ⟨β, h, U, hv, hcocart, hzero, hU⟩ := shiftedSlice X hX q hq one hpoint hBC
  refine ⟨β, h, U, hv, hcocart, hzero, hU,
    fun j ↦ oneFace_fiber_of_section q β h U hU j,
    ⟨oneFace_iso_of_section q β h U hU,
      oneFace_iso_of_section_proj q β h U hU,
      oneFace_iso_of_section_forget q β h U hU,
      ShiftSlice.relSlice_cocartesian q hq.2 (sectionMap q U) (sectionMap_comp q U)⟩⟩

/-- Moving witness on `I = Δ[1]` with the nonconstant diagonal section
`u : Δ[1] ⟶ Δ[1] ⊗ Δ[1]`: the actual section values at `0` and `1` are distinct,
every fiber of the one-face is identified with `(q_j)^{/u(j)}` over `q` and `Z`,
and the global one-face isomorphism retains both legs. -/
private theorem oneFace_movingWitness :
    let I : SSet.{u} := Δ[1]
    let Z : SSet.{u} := I ⊗ I
    let q : Z ⟶ I := snd I I
    let b : I ⊗ Δ[1] ⟶ I := fst I Δ[1]
    let u : I ⟶ Z := lift (𝟙 I) (𝟙 I)
    have hb₁ : (SSet.ι₁ : I ⟶ I ⊗ Δ[1]) ≫ b = 𝟙 I := SSet.ι₁_fst I
    have hu : u ≫ q = 𝟙 I := lift_snd (𝟙 I) (𝟙 I)
    let βZ : I ⊗ Δ[1] ⟶ Z := lift b b
    let β : Over.mk (𝟙 (I ⊗ Δ[1])) ⟶ Over.mk (pullback.snd q b) :=
      Over.homMk (pullback.lift βZ (𝟙 (I ⊗ Δ[1])) ((lift_snd b b).trans (Category.id_comp b).symm))
        (pullback.lift_snd _ _ _)
    let j₀ : (Δ[0] : SSet.{u}) ⟶ I := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
    let j₁ : (Δ[0] : SSet.{u}) ⟶ I := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)
    ShiftSlice.sectionValue q u hu j₀ ≫ pullback.fst q j₀ ≠
      ShiftSlice.sectionValue q u hu j₁ ≫ pullback.fst q j₁ ∧
    (∀ j : Δ[0] ⟶ I,
      let x := ShiftSlice.sectionValue q u hu j
      ∃ e : fatOvercategory x ≅ pullback (ShiftSlice.oneProjection q b β) j,
        e.hom ≫ ShiftSlice.oneForgetAt q b β hb₁ j = fatOvercategoryProjection x ∧
        e.hom ≫ pullback.fst (ShiftSlice.oneProjection q b β) j ≫ ShiftSlice.oneForget q b β =
          fatOvercategoryProjection x ≫ pullback.fst q j) ∧
    (∃ iso : ShiftSlice.oneFace q b β ≅ ShiftSlice.relSlice q u hu,
      iso.hom ≫ ShiftSlice.relSliceProj q u hu = ShiftSlice.oneProjection q b β ∧
      iso.hom ≫ ShiftSlice.relSliceForget q u hu = ShiftSlice.oneForget q b β) := by
  intro I Z q b u hb₁ hu βZ β j₀ j₁
  have hβ₁ : SSet.ι₁ ≫ β.left ≫ pullback.fst q b = u := by
    change SSet.ι₁ ≫ pullback.lift βZ (𝟙 _) _ ≫ pullback.fst q b = lift (𝟙 I) (𝟙 I)
    rw [pullback.lift_fst]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst, hb₁]
    · rw [Category.assoc, lift_snd, lift_snd, hb₁]
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have h01 := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Z ↦
      SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv (f ≫ fst I I))) heq
    rw [ShiftSlice.sectionValue_fst, ShiftSlice.sectionValue_fst, Category.assoc, Category.assoc] at h01
    change SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv (j₀ ≫ lift (𝟙 I) (𝟙 I) ≫ fst I I)) =
      SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv (j₁ ≫ lift (𝟙 I) (𝟙 I) ≫ fst I I)) at h01
    rw [lift_fst, Category.comp_id, Category.comp_id] at h01
    change SSet.stdSimplex.obj₀Equiv.{u} (SSet.yonedaEquiv (SSet.const.{u} (SSet.stdSimplex.obj₀Equiv.{u}.symm 0))) =
      SSet.stdSimplex.obj₀Equiv.{u} (SSet.yonedaEquiv (SSet.const.{u} (SSet.stdSimplex.obj₀Equiv.{u}.symm 1))) at h01
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h01
    exact absurd h01 (by decide)
  · intro j
    obtain ⟨e, h1, _, h3⟩ := ShiftSlice.oneFiberIso q b β u hb₁ hu hβ₁ j
    exact ⟨e, h1, h3⟩
  · exact ⟨ShiftSlice.oneFaceIso q b β u hb₁ hu hβ₁,
      ShiftSlice.oneFaceIso_proj q b β u hb₁ hu hβ₁,
      ShiftSlice.oneFaceIso_forget q b β u hb₁ hu hβ₁⟩

end

end HigherToposTheory.ShiftSection
