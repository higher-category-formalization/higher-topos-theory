module

public import HigherToposTheory.Chapter6.DerivedProperBaseChange.CoherentCone

public noncomputable section

open CategoryTheory Pretriangulated DerivedCategory CochainComplex.mappingCone

namespace HigherToposTheory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
variable {S T : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) (hT : T.ShortExact)

local notation "coneT" f => DerivedCategory.Q.mapTriangle.obj (triangle f)

set_option backward.isDefEq.respectTransparency false in
private theorem triangleOfSESIso_inv_natural (φ : S ⟶ T) :
    Q.mapTriangle.map (triangleMap S.f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm) ≫
        (triangleOfSESIso hT).inv =
      (triangleOfSESIso hS).inv ≫ triangleOfSES.map hS hT φ := by
  ext
  · change Q.map φ.τ₁ ≫ 𝟙 _ = 𝟙 _ ≫ Q.map φ.τ₁
    rw [Category.comp_id, Category.id_comp]
  · change Q.map φ.τ₂ ≫ 𝟙 _ = 𝟙 _ ≫ Q.map φ.τ₂
    rw [Category.comp_id, Category.id_comp]
  · change Q.map (map S.f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm) ≫ Q.map (descShortComplex T) =
      Q.map (descShortComplex S) ≫ Q.map φ.τ₃
    rw [← Functor.map_comp, ← Functor.map_comp, descShortComplex_naturality]

omit [HasDerivedCategory C] in
private theorem coneDesc_square (S : ShortComplex (CochainComplex C ℤ)) :
    inr S.f ≫ descShortComplex S = 𝟙 S.X₂ ≫ S.g := by simp

private def coneDesc (S : ShortComplex (CochainComplex C ℤ)) :
    (coneT (inr S.f)) ⟶ (coneT S.g) :=
  Q.mapTriangle.map (triangleMap _ _ (𝟙 _) (descShortComplex S)
    (coneDesc_square S))

omit [HasDerivedCategory C] in
private theorem coneMap_congr {K L K' L' : CochainComplex C ℤ}
    {f : K ⟶ L} {g : K' ⟶ L'} {a a' : K ⟶ K'} {b b' : L ⟶ L'}
    (ha : a = a') (hb : b = b') (h : f ≫ b = a ≫ g) (h' : f ≫ b' = a' ≫ g) :
    map f g a b h = map f g a' b' h' := by
  subst a'
  subst b'
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem coneDesc_natural (φ : S ⟶ T) :
    Q.mapTriangle.map (triangleMap _ _ φ.τ₂ (map S.f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm)
        (coneInr_square φ.τ₁ φ.τ₂ φ.comm₁₂.symm)) ≫ coneDesc T =
      coneDesc S ≫ Q.mapTriangle.map (triangleMap _ _ φ.τ₂ φ.τ₃ φ.comm₂₃.symm) := by
  ext
  · change Q.map φ.τ₂ ≫ Q.map (𝟙 _) = Q.map (𝟙 _) ≫ Q.map φ.τ₂
    simp
  · change Q.map (map S.f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm) ≫ Q.map (descShortComplex T) =
      Q.map (descShortComplex S) ≫ Q.map φ.τ₃
    rw [← Functor.map_comp, ← Functor.map_comp, descShortComplex_naturality]
  · change Q.map (map (inr S.f) (inr T.f) φ.τ₂ (map S.f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm) (coneInr_square φ.τ₁ φ.τ₂ φ.comm₁₂.symm)) ≫
      Q.map (map (inr T.f) T.g (𝟙 _) (descShortComplex T) (coneDesc_square T)) =
      Q.map (map (inr S.f) S.g (𝟙 _) (descShortComplex S) (coneDesc_square S)) ≫
        Q.map (map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm)
    rw [← Functor.map_comp, ← Functor.map_comp, ← map_comp, ← map_comp]
    apply congrArg Q.map
    exact coneMap_congr (by simp) (descShortComplex_naturality φ) _ _


set_option backward.isDefEq.respectTransparency false in
include hS in
private theorem coneDesc_isIso : IsIso (coneDesc S) := by
  have h₁ : IsIso (coneDesc S).hom₁ := by
    change IsIso (Q.map (𝟙 S.X₂))
    infer_instance
  have h₂ : IsIso (coneDesc S).hom₂ := by
    change IsIso (Q.map (descShortComplex S))
    have := quasiIso_descShortComplex hS
    infer_instance
  exact Triangle.isIso_of_isIsos (coneDesc S) h₁ h₂ (isIso₃_of_isIso₁₂ (coneDesc S)
    (DerivedCategory.mappingCone_triangle_distinguished _) (DerivedCategory.mappingCone_triangle_distinguished _)
    h₁ h₂)

/-- The triangle of a short exact sequence, rotated to start at its second
arrow, identifies with the standard derived cone of that arrow. -/
def rotateShortExactConeIso : (triangleOfSES hS).rotate ≅ coneT S.g :=
  (rotate _).mapIso (triangleOfSESIso hS) ≪≫ derivedRotateConeIso S.f ≪≫
    @asIso _ _ _ _ _ (coneDesc_isIso hS)

set_option backward.isDefEq.respectTransparency false in
/-- The identification with the cone of the second arrow is natural in maps
of short exact sequences. -/
theorem rotateShortExactConeIso_natural (φ : S ⟶ T) :
    (rotate _).map (triangleOfSES.map hS hT φ) ≫ (rotateShortExactConeIso hT).hom =
      (rotateShortExactConeIso hS).hom ≫
        Q.mapTriangle.map (triangleMap S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm) := by
  let A := Q.mapTriangle.map (triangleMap S.f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm)
  let B := Q.mapTriangle.map (triangleMap _ _ φ.τ₂ (map S.f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm)
    (coneInr_square φ.τ₁ φ.τ₂ φ.comm₁₂.symm))
  have h₁ : triangleOfSES.map hS hT φ ≫ (triangleOfSESIso hT).hom = (triangleOfSESIso hS).hom ≫ A := by
    apply (cancel_mono (triangleOfSESIso hT).inv).mp
    have hn := triangleOfSESIso_inv_natural hS hT φ
    change A ≫ (triangleOfSESIso hT).inv = (triangleOfSESIso hS).inv ≫ _ at hn
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, hn, Iso.hom_inv_id_assoc]
  have h₂ : (rotate _).map A ≫ (derivedRotateConeIso T.f).hom = (derivedRotateConeIso S.f).hom ≫ B := by
    apply (cancel_mono (derivedRotateConeIso T.f).inv).mp
    dsimp only [A, B]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
      derivedRotateConeIso_natural φ.τ₁ φ.τ₂ φ.comm₁₂.symm, Iso.hom_inv_id_assoc]
  simp only [rotateShortExactConeIso, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Category.assoc, ← Functor.map_comp, h₁, Functor.map_comp]
  simp only [Category.assoc, reassoc_of% h₂]
  have hn := coneDesc_natural φ
  change B ≫ coneDesc T = _ at hn
  rw [hn]

end HigherToposTheory
