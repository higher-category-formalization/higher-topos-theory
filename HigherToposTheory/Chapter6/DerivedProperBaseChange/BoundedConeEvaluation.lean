module

public import HigherToposTheory.Chapter6.DerivedProperBaseChange.CoherentCone

public noncomputable section

open CategoryTheory CategoryTheory.Limits Pretriangulated
open CochainComplex.mappingCone

namespace HigherToposTheory

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- The ordinary cochain cone of a map of bounded-below complexes remains
bounded below. -/
@[expose]
def boundedCone {K L : CochainComplex.Plus C} (f : K ⟶ L) : CochainComplex.Plus C :=
  ⟨CochainComplex.mappingCone f.hom, by
    obtain ⟨k, hk⟩ := K.property
    obtain ⟨l, hl⟩ := L.property
    exact ⟨min (k - 1) l, CochainComplex.isStrictlyGE_mappingCone f.hom k l _
      (by have := min_le_left (k - 1) l; omega) (min_le_right _ _)⟩⟩

/-- The usual cone triangle formed within bounded-below complexes. -/
@[expose]
def boundedConeTriangle {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    Triangle (CochainComplex.Plus C) :=
  Triangle.mk f (ObjectProperty.homMk (Y := boundedCone f) (inr f.hom))
    (ObjectProperty.homMk (X := boundedCone f) (Y := K⟦(1 : ℤ)⟧) ((triangle f.hom).mor₃ ≫
      ((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).inv.app K))

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the bound recovers the same cone triangle. -/
def boundedConeTriangleForget {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (CochainComplex.Plus.ι C).mapTriangle.obj (boundedConeTriangle f) ≅ triangle f.hom :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [boundedConeTriangle])
    (by simp [boundedConeTriangle]) (by simp [boundedConeTriangle, Category.assoc])

set_option backward.isDefEq.respectTransparency false in
/-- A commuting square acts on its bounded cone triangles. -/
def boundedConeTriangleMap {K L K' L' : CochainComplex.Plus C} {f : K ⟶ L} {f' : K' ⟶ L'}
    (a : K ⟶ K') (b : L ⟶ L') (w : f ≫ b = a ≫ f') :
    boundedConeTriangle f ⟶ boundedConeTriangle f' :=
  (CochainComplex.Plus.ι C).mapTriangle.preimage ((boundedConeTriangleForget f).hom ≫
    triangleMap _ _ a.hom b.hom (congrArg (fun g ↦ g.hom) w) ≫ (boundedConeTriangleForget f').inv)

set_option backward.isDefEq.respectTransparency false in
private theorem boundedConeTriangleMap_forget {K L K' L' : CochainComplex.Plus C} {f : K ⟶ L} {g : K' ⟶ L'}
    (a : K ⟶ K') (b : L ⟶ L') (h : f ≫ b = a ≫ g) :
    (CochainComplex.Plus.ι C).mapTriangle.map (boundedConeTriangleMap a b h) =
      (boundedConeTriangleForget f).hom ≫ triangleMap _ _ a.hom b.hom
        (congrArg (fun t ↦ t.hom) h) ≫ (boundedConeTriangleForget g).inv := by
  rw [boundedConeTriangleMap, Functor.map_preimage]

set_option backward.isDefEq.respectTransparency false in
theorem boundedConeTriangleMap_hom₁ {K L K' L' : CochainComplex.Plus C} {f : K ⟶ L} {g : K' ⟶ L'}
    (a : K ⟶ K') (b : L ⟶ L') (h : f ≫ b = a ≫ g) : (boundedConeTriangleMap a b h).hom₁ = a := by
  apply (CochainComplex.Plus.ι C).map_injective
  simpa [boundedConeTriangleForget, boundedConeTriangle] using
    congrArg TriangleMorphism.hom₁ (boundedConeTriangleMap_forget a b h)

set_option backward.isDefEq.respectTransparency false in
theorem boundedConeTriangleMap_hom₂ {K L K' L' : CochainComplex.Plus C} {f : K ⟶ L} {g : K' ⟶ L'}
    (a : K ⟶ K') (b : L ⟶ L') (h : f ≫ b = a ≫ g) : (boundedConeTriangleMap a b h).hom₂ = b := by
  apply (CochainComplex.Plus.ι C).map_injective
  simpa [boundedConeTriangleForget, boundedConeTriangle] using
    congrArg TriangleMorphism.hom₂ (boundedConeTriangleMap_forget a b h)

set_option backward.isDefEq.respectTransparency false in
/-- Composition of strict squares gives composition on bounded cone triangles. -/
theorem boundedConeTriangleMap_comp
    {K L K' L' K'' L'' : CochainComplex.Plus C} {f : K ⟶ L} {g : K' ⟶ L'} {j : K'' ⟶ L''}
    (a : K ⟶ K') (b : L ⟶ L') (h : f ≫ b = a ≫ g)
    (a' : K' ⟶ K'') (b' : L' ⟶ L'') (h' : g ≫ b' = a' ≫ j) :
    boundedConeTriangleMap a b h ≫ boundedConeTriangleMap a' b' h' =
      boundedConeTriangleMap (a ≫ a') (b ≫ b') (by rw [← Category.assoc, h, Category.assoc, h', Category.assoc]) := by
  apply (CochainComplex.Plus.ι C).mapTriangle.map_injective
  rw [Functor.map_comp, boundedConeTriangleMap_forget, boundedConeTriangleMap_forget,
    boundedConeTriangleMap_forget]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have he :
      triangleMap f.hom g.hom a.hom b.hom (congrArg (fun t ↦ t.hom) h) ≫
        triangleMap g.hom j.hom a'.hom b'.hom (congrArg (fun t ↦ t.hom) h') =
      triangleMap f.hom j.hom (a ≫ a').hom (b ≫ b').hom
        (congrArg (fun t ↦ t.hom) (show f ≫ (b ≫ b') = (a ≫ a') ≫ j by
          rw [← Category.assoc, h, Category.assoc, h', Category.assoc])) := by
    ext : 1
    · rfl
    · rfl
    · exact (map_comp _ _ _ _ _ (congrArg (fun t ↦ t.hom) h) _ _
        (congrArg (fun t ↦ t.hom) h')).symm
  rw [reassoc_of% he]

set_option backward.isDefEq.respectTransparency false in
/-- An additive functor preserves cone triangles of bounded-below complexes. -/
def boundedConeTriangleAdditiveIso (F : C ⥤ D) [F.Additive]
    {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    F.mapCochainComplexPlus.mapTriangle.obj (boundedConeTriangle f) ≅
      boundedConeTriangle (F.mapCochainComplexPlus.map f) :=
  (CochainComplex.Plus.ι D).mapTriangle.preimageIso
    ((Functor.mapTriangleCompIso _ _).symm.app _ ≪≫
      (Functor.mapTriangleIso F.mapCochainComplexPlusCompι).app _ ≪≫
      (Functor.mapTriangleCompIso _ _).app _ ≪≫
      (F.mapHomologicalComplex (.up ℤ)).mapTriangle.mapIso (boundedConeTriangleForget f) ≪≫
      mapTriangleIso f.hom F ≪≫ (boundedConeTriangleForget (F.mapCochainComplexPlus.map f)).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem boundedConeTriangleAdditiveIso_natural {F G : C ⥤ D} [F.Additive] [G.Additive]
    (τ : F ⟶ G) {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mapTrianglesNatTrans τ.mapCochainComplexPlus).app (boundedConeTriangle f) ≫
        (boundedConeTriangleAdditiveIso G f).hom =
      (boundedConeTriangleAdditiveIso F f).hom ≫ boundedConeTriangleMap
        (τ.mapCochainComplexPlus.app K) (τ.mapCochainComplexPlus.app L)
        (τ.mapCochainComplexPlus.naturality f) := by
  apply (CochainComplex.Plus.ι D).mapTriangle.map_injective
  simp only [Functor.map_comp, boundedConeTriangleAdditiveIso, boundedConeTriangleMap,
    Functor.preimageIso_hom, Functor.map_preimage]
  ext : 1
  · simp [mapTrianglesNatTrans, boundedConeTriangleForget, boundedConeTriangle, mapTriangleIso]
  · simp [mapTrianglesNatTrans, boundedConeTriangleForget, boundedConeTriangle, mapTriangleIso]
  · simpa [mapTrianglesNatTrans, boundedConeTriangleForget, boundedConeTriangle, boundedCone, mapTriangleIso, Category.assoc] using
      mapCone_natural_functor f.hom τ

section Derived

variable [HasDerivedCategory C] [HasDerivedCategory D]

local notation "Q₊" => DerivedCategory.Plus.Q
local notation "ι" => DerivedCategory.Plus.ι

/-- A bounded cone triangle localizes to the usual unbounded derived cone. -/
def boundedDerivedConeForget {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (ι).mapTriangle.obj (Q₊.mapTriangle.obj (boundedConeTriangle f)) ≅
      DerivedCategory.Q.mapTriangle.obj (triangle f.hom) :=
  (Functor.mapTriangleCompIso _ _).symm.app _ ≪≫
    (Functor.mapTriangleIso (DerivedCategory.Plus.QCompιIso C)).app _ ≪≫
    (Functor.mapTriangleCompIso _ _).app _ ≪≫
    DerivedCategory.Q.mapTriangle.mapIso (boundedConeTriangleForget f)

set_option backward.isDefEq.respectTransparency false in
theorem boundedDerivedConeForget_natural
    {K L K' L' : CochainComplex.Plus C} {f : K ⟶ L} {g : K' ⟶ L'}
    (a : K ⟶ K') (b : L ⟶ L') (h : f ≫ b = a ≫ g) :
    (ι).mapTriangle.map (Q₊.mapTriangle.map (boundedConeTriangleMap a b h)) ≫
        (boundedDerivedConeForget g).hom =
      (boundedDerivedConeForget f).hom ≫
        DerivedCategory.Q.mapTriangle.map (triangleMap _ _ a.hom b.hom (congrArg (fun t ↦ t.hom) h)) := by
  have e := boundedConeTriangleMap_forget a b h
  have e₁ := congrArg TriangleMorphism.hom₁ e
  have e₂ := congrArg TriangleMorphism.hom₂ e
  have e₃ := congrArg TriangleMorphism.hom₃ e
  simp [boundedConeTriangleForget, boundedConeTriangle] at e₁ e₂ e₃
  ext : 1
  all_goals simp [boundedDerivedConeForget, boundedConeTriangleForget, boundedConeTriangle]
  · change DerivedCategory.Q.map (boundedConeTriangleMap a b h).hom₁.hom ≫ 𝟙 _ =
      𝟙 _ ≫ DerivedCategory.Q.map a.hom
    rw [Category.comp_id, Category.id_comp, e₁]
  · change DerivedCategory.Q.map (boundedConeTriangleMap a b h).hom₂.hom ≫ 𝟙 _ =
      𝟙 _ ≫ DerivedCategory.Q.map b.hom
    rw [Category.comp_id, Category.id_comp, e₂]
  · change DerivedCategory.Q.map (boundedConeTriangleMap a b h).hom₃.hom ≫ 𝟙 _ =
      𝟙 _ ≫ DerivedCategory.Q.map (map f.hom g.hom a.hom b.hom (congrArg (fun t ↦ t.hom) h))
    rw [Category.comp_id, Category.id_comp]
    change _ = map f.hom g.hom a.hom b.hom (congrArg (fun t ↦ t.hom) h) ≫
      𝟙 (CochainComplex.mappingCone g.hom) at e₃
    rw [Category.comp_id] at e₃
    exact congrArg DerivedCategory.Q.map e₃


theorem boundedDerivedCone_distinguished {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    Q₊.mapTriangle.obj (boundedConeTriangle f) ∈ distTriang (DerivedCategory.Plus C) :=
  isomorphic_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished f.hom) _
    (boundedDerivedConeForget f)

/-- A strict square with two quasi-isomorphisms induces an isomorphism of
bounded-below derived cone triangles. -/
@[expose]
def boundedDerivedConeMapIso {K L K' L' : CochainComplex.Plus C} {f : K ⟶ L} {g : K' ⟶ L'}
    (a : K ⟶ K') (b : L ⟶ L') (h : f ≫ b = a ≫ g) (ha : QuasiIso a.hom) (hb : QuasiIso b.hom) :
    Q₊.mapTriangle.obj (boundedConeTriangle f) ≅ Q₊.mapTriangle.obj (boundedConeTriangle g) :=
  let m := Q₊.mapTriangle.map (boundedConeTriangleMap a b h)
  have h₁ : IsIso m.hom₁ := by
    change IsIso (Q₊.map (boundedConeTriangleMap a b h).hom₁)
    rw [boundedConeTriangleMap_hom₁]
    exact Localization.inverts Q₊ (CochainComplex.Plus.quasiIso C) a ha
  have h₂ : IsIso m.hom₂ := by
    change IsIso (Q₊.map (boundedConeTriangleMap a b h).hom₂)
    rw [boundedConeTriangleMap_hom₂]
    exact Localization.inverts Q₊ (CochainComplex.Plus.quasiIso C) b hb
  have := Triangle.isIso_of_isIsos m h₁ h₂ (isIso₃_of_isIso₁₂ m
    (boundedDerivedCone_distinguished f) (boundedDerivedCone_distinguished g) h₁ h₂)
  asIso m

variable [EnoughInjectives C]

/-- On a cone triangle, ordinary evaluation maps to right-derived evaluation
using the actual derived-functor unit at all three vertices. -/
def boundedDerivedConeUnit (F : C ⥤ D) [F.Additive] {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    Q₊.mapTriangle.obj (boundedConeTriangle (F.mapCochainComplexPlus.map f)) ⟶
      F.rightDerivedFunctorPlus.mapTriangle.obj (Q₊.mapTriangle.obj (boundedConeTriangle f)) :=
  Q₊.mapTriangle.map (boundedConeTriangleAdditiveIso F f).inv ≫
    (Functor.mapTriangleCompIso _ _).inv.app _ ≫
    (mapTrianglesNatTrans F.rightDerivedFunctorPlusUnit).app _ ≫
    (Functor.mapTriangleCompIso _ _).hom.app _

set_option backward.isDefEq.respectTransparency false in
theorem boundedDerivedConeUnit_hom₁ (F : C ⥤ D) [F.Additive]
    {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (boundedDerivedConeUnit F f).hom₁ = F.rightDerivedFunctorPlusUnit.app K := by
  have h : (boundedConeTriangleAdditiveIso F f).inv.hom₁ = 𝟙 _ := by
    apply (CochainComplex.Plus.ι D).map_injective
    change ((CochainComplex.Plus.ι D).mapTriangle.map (boundedConeTriangleAdditiveIso F f).inv).hom₁ =
      𝟙 _
    simp [boundedConeTriangleAdditiveIso, Functor.preimageIso_inv, boundedConeTriangleForget, boundedConeTriangle, mapTriangleIso, CategoryTheory.Functor.map_id]
  simp [boundedDerivedConeUnit, mapTrianglesNatTrans, h]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem boundedDerivedConeUnit_hom₂ (F : C ⥤ D) [F.Additive]
    {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (boundedDerivedConeUnit F f).hom₂ = F.rightDerivedFunctorPlusUnit.app L := by
  have h : (boundedConeTriangleAdditiveIso F f).inv.hom₂ = 𝟙 _ := by
    apply (CochainComplex.Plus.ι D).map_injective
    change ((CochainComplex.Plus.ι D).mapTriangle.map (boundedConeTriangleAdditiveIso F f).inv).hom₂ =
      𝟙 _
    simp [boundedConeTriangleAdditiveIso, Functor.preimageIso_inv, boundedConeTriangleForget, boundedConeTriangle, mapTriangleIso, CategoryTheory.Functor.map_id]
  simp [boundedDerivedConeUnit, mapTrianglesNatTrans, h]
  rfl

/-- A cone computes derived evaluation whenever its two input complexes
compute derived evaluation through the unit. -/
theorem boundedDerivedConeUnit_isIso (F : C ⥤ D) [F.Additive]
    {K L : CochainComplex.Plus C} (f : K ⟶ L)
    (hK : IsIso (F.rightDerivedFunctorPlusUnit.app K))
    (hL : IsIso (F.rightDerivedFunctorPlusUnit.app L)) : IsIso (boundedDerivedConeUnit F f) := by
  have h₁ : IsIso (boundedDerivedConeUnit F f).hom₁ := by rwa [boundedDerivedConeUnit_hom₁ F f]
  have h₂ : IsIso (boundedDerivedConeUnit F f).hom₂ := by rwa [boundedDerivedConeUnit_hom₂ F f]
  exact Triangle.isIso_of_isIsos (boundedDerivedConeUnit F f) h₁ h₂
    (isIso₃_of_isIso₁₂ (boundedDerivedConeUnit F f) (boundedDerivedCone_distinguished _)
      (F.rightDerivedFunctorPlus.map_distinguished _ (boundedDerivedCone_distinguished f)) h₁ h₂)

set_option backward.isDefEq.respectTransparency false in
/-- The derived comparison on cone triangles respects a transformation of the
evaluation functors, with the strict map of evaluated cones on the left. -/
theorem boundedDerivedConeUnit_natural {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G)
    {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    Q₊.mapTriangle.map (boundedConeTriangleMap
        (τ.mapCochainComplexPlus.app K) (τ.mapCochainComplexPlus.app L)
        (τ.mapCochainComplexPlus.naturality f)) ≫ boundedDerivedConeUnit G f =
      boundedDerivedConeUnit F f ≫
        (mapTrianglesNatTrans τ.rightDerivedFunctorPlus).app (Q₊.mapTriangle.obj (boundedConeTriangle f)) := by
  let T := boundedConeTriangle f
  let eF := boundedConeTriangleAdditiveIso F f
  let eG := boundedConeTriangleAdditiveIso G f
  let g := boundedConeTriangleMap (τ.mapCochainComplexPlus.app K) (τ.mapCochainComplexPlus.app L)
    (τ.mapCochainComplexPlus.naturality f)
  let d := (mapTrianglesNatTrans τ.mapCochainComplexPlus).app T
  have hn : g ≫ eG.inv = eF.inv ≫ d := by
    apply (cancel_epi eF.hom).mp
    change eF.hom ≫ g ≫ eG.inv = eF.hom ≫ eF.inv ≫ d
    have he := boundedConeTriangleAdditiveIso_natural τ f
    change d ≫ eG.hom = eF.hom ≫ g at he
    rw [← Category.assoc, ← he]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have hc : Q₊.mapTriangle.map d ≫ (Functor.mapTriangleCompIso _ _).inv.app T ≫
        (mapTrianglesNatTrans G.rightDerivedFunctorPlusUnit).app T ≫
        (Functor.mapTriangleCompIso _ _).hom.app T =
      (Functor.mapTriangleCompIso _ _).inv.app T ≫
        (mapTrianglesNatTrans F.rightDerivedFunctorPlusUnit).app T ≫
        (Functor.mapTriangleCompIso _ _).hom.app T ≫
        (mapTrianglesNatTrans τ.rightDerivedFunctorPlus).app (Q₊.mapTriangle.obj T) := by
    ext : 1
    · simp [d, mapTrianglesNatTrans]
    · simp [d, mapTrianglesNatTrans]
    · simp [d, mapTrianglesNatTrans]
  simp only [boundedDerivedConeUnit, Category.assoc]
  change Q₊.mapTriangle.map g ≫ Q₊.mapTriangle.map eG.inv ≫ _ = Q₊.mapTriangle.map eF.inv ≫ _
  rw [← Functor.map_comp_assoc, hn, Functor.map_comp, Category.assoc, hc]

end Derived

end HigherToposTheory
