module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

public noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex Pretriangulated
open HomologicalComplex

namespace HigherToposTheory

section MapTriangles

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive D] {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]

/-- A shift-compatible transformation acts on the three components of a triangle. -/
@[expose]
def mapTrianglesNatTrans (τ : F ⟶ G) [NatTrans.CommShift τ ℤ] :
    F.mapTriangle ⟶ G.mapTriangle where
  app T :=
    Triangle.homMk _ _ (τ.app T.obj₁) (τ.app T.obj₂) (τ.app T.obj₃)
      (τ.naturality T.mor₁) (τ.naturality T.mor₂) (by
        change (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app _) ≫ _ =
          _ ≫ (G.map T.mor₃ ≫ (G.commShiftIso (1 : ℤ)).hom.app _)
        rw [Category.assoc, NatTrans.shift_app_comm τ, ← Category.assoc, τ.naturality, Category.assoc])
  naturality _ _ u := by
    ext
    · exact τ.naturality u.hom₁
    · exact τ.naturality u.hom₂
    · exact τ.naturality u.hom₃

end MapTriangles

section Cone

open CochainComplex.mappingCone

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {K L : CochainComplex C ℤ} (f : K ⟶ L)
  {F G : C ⥤ D} [F.Additive] [G.Additive]

local notation "MC" F => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "NT" τ => NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)

set_option backward.isDefEq.respectTransparency false in
/-- The additive-functor comparison for mapping cones respects a natural
transformation, with its actual cone map on the right. -/
theorem mapCone_natural_functor (τ : F ⟶ G) :
    (NT τ).app (CochainComplex.mappingCone f) ≫ (mapHomologicalComplexIso f G).hom =
      (mapHomologicalComplexIso f F).hom ≫
        map ((MC F).map f) ((MC G).map f) ((NT τ).app K) ((NT τ).app L)
          ((NT τ).naturality f) := by
  ext n : 1
  simp only [comp_f, mapHomologicalComplexIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    mapHomologicalComplexXIso_eq f F n (n + 1) rfl, mapHomologicalComplexXIso_eq f G n (n + 1) rfl,
    mapHomologicalComplexXIso'_hom, NatTrans.mapHomologicalComplex_app_f, CategoryTheory.Preadditive.comp_add,
    CategoryTheory.Preadditive.add_comp, Category.assoc, ← τ.naturality_assoc]
  simp [map]

end Cone

section Rotate

open CochainComplex.mappingCone

variable {C : Type*} [Category* C] [Abelian C]
variable {K L K' L' : CochainComplex C ℤ} {f : K ⟶ L} {f' : K' ⟶ L'}
variable (a : K ⟶ K') (b : L ⟶ L') (w : f ≫ b = a ≫ f')

theorem coneInr_square :
    inr f ≫ map f f' a b w = b ≫ inr f' :=
  (triangleMap f f' a b w).comm₂

set_option backward.isDefEq.respectTransparency false in
/-- The contraction of the iterated cone used by Verdier rotation commutes
strictly with the original commuting square. -/
theorem rotateConeInv_natural :
    map (inr f) (inr f') b (map f f' a b w) (coneInr_square a b w) ≫
        (rotateHomotopyEquiv f').inv =
      (rotateHomotopyEquiv f).inv ≫ (shiftFunctor _ (1 : ℤ)).map a := by
  ext n : 1
  apply ext_from _ (n + 1) n rfl
  · simp only [comp_f, rotateHomotopyEquiv, map, inl_v_desc_f_assoc,
      Cochain.zero_v, zero_comp]
    rw [Cochain.comp_v _ _ _ (n + 1) (n + 1) n (by simp) (by omega)]
    simp
  · simpa only [comp_f, Category.assoc, rotateHomotopyEquiv, map, inr_f_desc_f_assoc,
      inr_f_desc_f, triangleMap_hom₁, triangleMap_hom₃] using
      congrArg (fun g ↦ g.f n) (triangleMap f f' a b w).comm₃.symm

end Rotate

section DerivedRotate

open DerivedCategory CochainComplex.mappingCone

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
variable {K L K' L' : CochainComplex C ℤ} {f : K ⟶ L} {f' : K' ⟶ L'}

local notation "coneT" f => DerivedCategory.Q.mapTriangle.obj (triangle f)

private def rotateConeShiftIso (f : K ⟶ L) :
    Q.obj (CochainComplex.mappingCone (inr f)) ≅ (Q.obj K)⟦(1 : ℤ)⟧ :=
  let e := rotateHomotopyEquiv f
  { hom := Q.map e.inv ≫ (Q.commShiftIso (1 : ℤ)).hom.app K
    inv := (Q.commShiftIso (1 : ℤ)).inv.app K ≫ Q.map e.hom
    hom_inv_id := by
      simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp]
      rw [Q_map_eq_of_homotopy C e.homotopyInvHomId, CategoryTheory.Functor.map_id]
    inv_hom_id := by
      simp only [Category.assoc, ← Functor.map_comp_assoc]
      rw [Q_map_eq_of_homotopy C e.homotopyHomInvId, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app]
      rfl }

set_option backward.isDefEq.respectTransparency false in
/-- Verdier rotation of the localized cone triangle is the localized cone
triangle of its second map. -/
def derivedRotateConeIso (f : K ⟶ L) : (coneT f).rotate ≅ coneT (inr f) :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (rotateConeShiftIso f).symm
    (by simp) (by
      change (Q.map (triangle f).mor₃ ≫ (Q.commShiftIso (1 : ℤ)).hom.app K) ≫
          ((Q.commShiftIso (1 : ℤ)).inv.app K ≫ Q.map (rotateHomotopyEquiv f).hom) =
        𝟙 _ ≫ Q.map (inr (inr f))
      simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Category.id_comp, ← Functor.map_comp]
      exact Q_map_eq_of_homotopy C (rotateHomotopyEquivComm₂Homotopy f))
    (by
      simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
      change -(Q.map f)⟦(1 : ℤ)⟧' =
        ((Q.commShiftIso (1 : ℤ)).inv.app K ≫ Q.map (rotateHomotopyEquiv f).hom) ≫
          (Q.map (triangle (inr f)).mor₃ ≫ (Q.commShiftIso (1 : ℤ)).hom.app L)
      simp only [Category.assoc, ← Functor.map_comp_assoc, rotateHomotopyEquiv_comm₃, Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg,
        Functor.commShiftIso_hom_naturality, Iso.inv_hom_id_app_assoc])

set_option backward.isDefEq.respectTransparency false in
/-- The rotation isomorphism respects a strict square before localization. -/
theorem derivedRotateConeIso_natural (a : K ⟶ K') (b : L ⟶ L') (w : f ≫ b = a ≫ f') :
    Q.mapTriangle.map (triangleMap (inr f) (inr f') b (map f f' a b w) (coneInr_square a b w)) ≫
        (derivedRotateConeIso f').inv =
      (derivedRotateConeIso f).inv ≫ (rotate _).map (Q.mapTriangle.map (triangleMap f f' a b w)) := by
  ext
  · change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp]
    rfl
  · change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp]
    rfl
  · change Q.map (map (inr f) (inr f') b (map f f' a b w) (coneInr_square a b w)) ≫
        (Q.map (rotateHomotopyEquiv f').inv ≫ (Q.commShiftIso (1 : ℤ)).hom.app K') =
      (Q.map (rotateHomotopyEquiv f).inv ≫ (Q.commShiftIso (1 : ℤ)).hom.app K) ≫ (Q.map a)⟦(1 : ℤ)⟧'
    rw [← Category.assoc, ← Q.map_comp, rotateConeInv_natural, Q.map_comp, Category.assoc,
      Category.assoc, Functor.commShiftIso_hom_naturality]

end DerivedRotate

end HigherToposTheory
