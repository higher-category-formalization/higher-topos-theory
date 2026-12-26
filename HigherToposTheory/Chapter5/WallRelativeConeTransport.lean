module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomotopyCofiber
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology

import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-!
# Transport of the relative chain cone

For the algebraic step in Wall's finiteness argument used in HTT Remark 5.4.1.6,
replacing the target chains by a chain homotopy equivalent model preserves the
chain homotopy type of the actual relative cone.
When the cone map's input is the first map of a short exact sequence,
the canonical map from the cone to the quotient is a quasi-isomorphism.
A homotopy-commutative square induces a map of the actual cones, and this map
is a quasi-isomorphism when both vertical maps are.
The cone of a stalk map that induces an isomorphism in the stalk degree
kills that homology group and preserves the others via the canonical inclusion.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open ComplexShape (embeddingDownNat)

namespace HigherToposTheory

universe u v

section

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A] [HasBinaryBiproducts A]
  {C D P : ChainComplex A ℕ}

private theorem down_has_prev (n : ℕ) : ∃ i, (ComplexShape.down ℕ).Rel i n :=
  ⟨n + 1, rfl⟩

omit [HasZeroObject A] in
/-- The map on the actual cones induced by the square with identity on the source. -/
noncomputable def wallRelativeConeMap (f : C ⟶ D) (g : D ⟶ P) :
    homotopyCofiber f ⟶ homotopyCofiber (f ≫ g) :=
  homotopyCofiber.mapArrowHom f (f ≫ g) down_has_prev
    (Arrow.homMk (𝟙 C) g (by simp))

section

open homotopyCofiber

variable {C' D' : ChainComplex A ℕ} {f : C ⟶ D} {f' : C' ⟶ D'}
  {a : C ⟶ C'} {b : D ⟶ D'}

omit [HasZeroObject A] in
/-- The map of the actual cones of a square that commutes up to the given homotopy. -/
noncomputable def wallRelativeConeMapOfHomotopy (H : Homotopy (f ≫ b) (a ≫ f')) :
    homotopyCofiber f ⟶ homotopyCofiber f' :=
  desc f (b ≫ inr f')
    ((Homotopy.ofEq (Category.assoc f b (inr f')).symm).trans
      ((H.compRight (inr f')).trans
        ((Homotopy.ofEq (Category.assoc a f' (inr f'))).trans
          (((inrCompHomotopy f' down_has_prev).compLeft a).trans
            (Homotopy.ofEq Limits.comp_zero)))))

omit [HasZeroObject A] in
@[reassoc]
theorem inr_wallRelativeConeMapOfHomotopy (H : Homotopy (f ≫ b) (a ≫ f')) :
    inr f ≫ wallRelativeConeMapOfHomotopy H = b ≫ inr f' := by
  rw [wallRelativeConeMapOfHomotopy, inr_desc]

omit [HasZeroObject A] in
@[reassoc]
theorem inlX_wallRelativeConeMapOfHomotopy (H : Homotopy (f ≫ b) (a ≫ f'))
    (i j : ℕ) (h : (ComplexShape.down ℕ).Rel j i) :
    inlX f i j h ≫ (wallRelativeConeMapOfHomotopy H).f j =
      a.f i ≫ inlX f' i j h + H.hom i j ≫ inrX f' j := by
  rw [wallRelativeConeMapOfHomotopy, inlX_desc_f]
  simp only [Homotopy.trans_hom, Homotopy.ofEq_hom, Pi.zero_apply, zero_add,
    Homotopy.compRight_hom, Homotopy.compLeft_hom, inr_f, inrCompHomotopy_hom _ _ _ _ h,
    add_comm]

omit [HasZeroObject A] in
theorem wallRelativeConeMapOfHomotopy_ofEq (h : f ≫ b = a ≫ f') :
    wallRelativeConeMapOfHomotopy (Homotopy.ofEq h) =
      mapArrowHom f f' (fun n => ⟨n + 1, rfl⟩) (Arrow.homMk a b h.symm) := by
  unfold wallRelativeConeMapOfHomotopy mapArrowHom
  congr 1
  ext i j
  simp [Homotopy.trans_hom, Homotopy.compRight_hom, Homotopy.compLeft_hom]

end

open homotopyCofiber in
private noncomputable def coneExtensionComparison (f : C ⟶ D) :
    CochainComplex.mappingCone (extendMap f embeddingDownNat) ⟶
      (homotopyCofiber f).extend embeddingDownNat :=
  desc _ (extendMap (inr f) embeddingDownNat)
    ((Homotopy.ofEq (extendMap_comp _ _ _).symm).trans
      (((inrCompHomotopy f down_has_prev).extend embeddingDownNat).trans
        (Homotopy.ofEq (extendMap_zero _ _ _))))

open homotopyCofiber in
@[reassoc]
private lemma inrX_coneExtensionComparison (f : C ⟶ D) (n : ℕ) :
    inrX (extendMap f embeddingDownNat) (embeddingDownNat.f n) ≫
        (coneExtensionComparison f).f (embeddingDownNat.f n) =
      (D.extendXIso embeddingDownNat rfl).hom ≫ inrX f n ≫
        ((homotopyCofiber f).extendXIso embeddingDownNat rfl).inv := by
  rw [coneExtensionComparison, inrX_desc_f, extendMap_f _ _ rfl, inr_f]

open homotopyCofiber in
@[reassoc]
private lemma inlX_coneExtensionComparison (f : C ⟶ D) (i j : ℕ)
    (h : (ComplexShape.down ℕ).Rel j i) :
    inlX (extendMap f embeddingDownNat) (embeddingDownNat.f i) (embeddingDownNat.f j)
        (embeddingDownNat.rel h) ≫ (coneExtensionComparison f).f (embeddingDownNat.f j) =
      (C.extendXIso embeddingDownNat rfl).hom ≫ inlX f i j h ≫
        ((homotopyCofiber f).extendXIso embeddingDownNat rfl).inv := by
  rw [coneExtensionComparison, inlX_desc_f]
  simp only [Homotopy.trans_hom, Homotopy.ofEq_hom, Pi.zero_apply, zero_add, add_zero,
    Homotopy.extend_hom_eq _ embeddingDownNat rfl rfl, inrCompHomotopy_hom _ _ _ _ h]

private lemma not_mem_embeddingDownNat (n : ℤ) (hn : 0 < n) (i : ℕ) :
    embeddingDownNat.f i ≠ n := by
  rw [ComplexShape.embeddingDownNat_f]
  omega

open homotopyCofiber in
set_option backward.isDefEq.respectTransparency false in
private lemma isIso_coneExtensionComparison (f : C ⟶ D) :
    IsIso (coneExtensionComparison f) := by
  let f' := extendMap f embeddingDownNat
  have (n : ℤ) : IsIso ((coneExtensionComparison f).f n) := by
    by_cases hn : 0 < n
    · have h₁ : IsZero ((CochainComplex.mappingCone f').X n) :=
        (CochainComplex.mappingCone.isZero_X_iff _ _).mpr
          ⟨C.isZero_extend_X _ _ (not_mem_embeddingDownNat _ (by omega)),
            D.isZero_extend_X _ _ (not_mem_embeddingDownNat _ hn)⟩
      exact h₁.isIso ((homotopyCofiber f).isZero_extend_X _ _
        (not_mem_embeddingDownNat _ hn)) _
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, embeddingDownNat.f i = n := by
        refine ⟨(-n).toNat, ?_⟩
        rw [ComplexShape.embeddingDownNat_f]
        omega
      cases i with
      | zero =>
        have hl : IsZero ((C.extend embeddingDownNat).X 1) :=
          C.isZero_extend_X _ _ (not_mem_embeddingDownNat 1 (by decide))
        let r : (D.extend embeddingDownNat).X (embeddingDownNat.f 0) ≅
            (CochainComplex.mappingCone (extendMap f embeddingDownNat)).X (embeddingDownNat.f 0) :=
          { hom := inrX f' 0
            inv := sndX f' 0
            hom_inv_id := inrX_sndX _ _
            inv_hom_id := by
              apply ext_from_X f' 1 0 (by decide)
              · exact hl.eq_of_src _ _
              · change inrX f' 0 ≫ sndX f' 0 ≫ inrX f' 0 =
                    inrX f' 0 ≫ 𝟙 (X f' 0)
                simp }
        let s : D.X 0 ≅ (homotopyCofiber f).X 0 :=
          { hom := inrX f 0
            inv := sndX f 0
            hom_inv_id := inrX_sndX _ _
            inv_hom_id := sndX_inrX _ _ (by decide) }
        let t := (D.extendXIso embeddingDownNat rfl) ≪≫ s ≪≫
          ((homotopyCofiber f).extendXIso embeddingDownNat rfl).symm
        have heq : r.hom ≫ (coneExtensionComparison f).f (embeddingDownNat.f 0) =
            t.hom :=
          inrX_coneExtensionComparison f 0
        have heq' : (coneExtensionComparison f).f (embeddingDownNat.f 0) =
            (r.symm ≪≫ t).hom := by
          change _ = r.inv ≫ t.hom
          rw [← heq, Iso.inv_hom_id_assoc]
        rw [heq']
        exact (r.symm ≪≫ t).isIso_hom
      | succ i =>
        have h : (ComplexShape.down ℕ).Rel (i + 1) i := rfl
        let j := embeddingDownNat.f (i + 1)
        let k := embeddingDownNat.f i
        let h' := embeddingDownNat.rel h
        let q := XIsoBiprod f' j k h' ≪≫
          biprod.mapIso (C.extendXIso embeddingDownNat rfl) (D.extendXIso embeddingDownNat rfl) ≪≫
          (XIsoBiprod f (i + 1) i h).symm ≪≫
          ((homotopyCofiber f).extendXIso embeddingDownNat rfl).symm
        have heq : (coneExtensionComparison f).f j = q.hom := by
          apply ext_from_X f' k j h'
          · rw [inlX_coneExtensionComparison f i (i + 1) h]
            simp [q, biprod.mapIso]
          · rw [inrX_coneExtensionComparison f (i + 1)]
            simp [q, biprod.mapIso]
        rw [heq]
        exact q.isIso_hom
  exact Hom.isIso_of_components _

omit [HasZeroObject A] in
@[reassoc]
theorem inr_wallRelativeConeMap (f : C ⟶ D) (g : D ⟶ P) :
    homotopyCofiber.inr f ≫ wallRelativeConeMap f g = g ≫ homotopyCofiber.inr (f ≫ g) := by
  rw [wallRelativeConeMap, homotopyCofiber.mapArrowHom, homotopyCofiber.inr_desc]
  rfl

open homotopyCofiber in
omit [HasZeroObject A] in
@[reassoc]
private lemma inrX_wallRelativeConeMap (f : C ⟶ D) (g : D ⟶ P) (n : ℕ) :
    inrX f n ≫ (wallRelativeConeMap f g).f n = g.f n ≫ inrX (f ≫ g) n := by
  simpa only [comp_f, inr_f] using congrArg (fun f => f.f n) (inr_wallRelativeConeMap f g)

open homotopyCofiber in
omit [HasZeroObject A] in
@[reassoc]
private lemma inlX_wallRelativeConeMap (f : C ⟶ D) (g : D ⟶ P) (i j : ℕ)
    (h : (ComplexShape.down ℕ).Rel j i) :
    inlX f i j h ≫ (wallRelativeConeMap f g).f j = inlX (f ≫ g) i j h := by
  rw [wallRelativeConeMap, mapArrowHom, inlX_desc_f]
  simp only [Homotopy.trans_hom, Homotopy.ofEq_hom, Pi.zero_apply, zero_add, add_zero,
    Homotopy.compLeft_hom, Arrow.homMk_left, id_f, Category.id_comp,
    inrCompHomotopy_hom _ _ _ _ h]

omit [HasBinaryBiproducts A] in
private lemma extend_square (f : C ⟶ D) (g : D ⟶ P) :
    extendMap f embeddingDownNat ≫ extendMap g embeddingDownNat =
      (𝟙 (C.extend embeddingDownNat)) ≫ extendMap (f ≫ g) embeddingDownNat := by
  rw [extendMap_comp, Category.id_comp]

open homotopyCofiber CochainComplex in
set_option backward.isDefEq.respectTransparency false in
private lemma coneExtensionComparison_natural (f : C ⟶ D) (g : D ⟶ P) :
    coneExtensionComparison f ≫ extendMap (wallRelativeConeMap f g) embeddingDownNat =
      mappingCone.map _ _ (𝟙 _) _ (extend_square f g) ≫ coneExtensionComparison (f ≫ g) := by
  ext n
  simp only [comp_f]
  -- Test on each summand, whose degree is either in the image of the embedding or zero.
  refine (fun (k : ℤ) (hk : (ComplexShape.up ℤ).Rel n k) =>
    ext_from_X (extendMap f embeddingDownNat) k n hk ?_ ?_) (n + 1) (by rfl)
  · by_cases hn : 0 < k
    · exact (C.isZero_extend_X _ _ (not_mem_embeddingDownNat _ hn)).eq_of_src _ _
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, embeddingDownNat.f i = k := by
        refine ⟨(-k).toNat, ?_⟩
        rw [ComplexShape.embeddingDownNat_f]
        omega
      have hj : embeddingDownNat.f (i + 1) = n := by
        change n + 1 = embeddingDownNat.f i at hk
        rw [ComplexShape.embeddingDownNat_f] at hk ⊢
        omega
      subst n
      have h : (ComplexShape.down ℕ).Rel (i + 1) i := rfl
      have hmap :
          inlX (extendMap f embeddingDownNat) (embeddingDownNat.f i) (embeddingDownNat.f (i + 1))
              (embeddingDownNat.rel h) ≫ (mappingCone.map _ _ (𝟙 _) _
                (extend_square f g)).f (embeddingDownNat.f (i + 1)) =
            inlX (extendMap (f ≫ g) embeddingDownNat) (embeddingDownNat.f i)
              (embeddingDownNat.f (i + 1)) (embeddingDownNat.rel h) := by
        have hi : embeddingDownNat.f i + (-1) = embeddingDownNat.f (i + 1) := by
          simp only [ComplexShape.embeddingDownNat_f, Nat.cast_add, Nat.cast_one]
          omega
        rw [mappingCone.map]
        change (mappingCone.inl (extendMap f embeddingDownNat)).v _ _ hi ≫ _ =
          (mappingCone.inl (extendMap (f ≫ g) embeddingDownNat)).v _ _ hi
        simp only [mappingCone.inl_v_desc_f, HomComplex.Cochain.id_comp]
      have hleft := congrArg (· ≫
        (extendMap (wallRelativeConeMap f g) embeddingDownNat).f (embeddingDownNat.f (i + 1)))
        (inlX_coneExtensionComparison f i (i + 1) h)
      simp only [Category.assoc] at hleft
      rw [hleft, reassoc_of% hmap, inlX_coneExtensionComparison (f ≫ g) i (i + 1) h]
      simp only [extendMap_f _ _ rfl, Iso.inv_hom_id_assoc, inlX_wallRelativeConeMap_assoc]
  · by_cases hn : 0 < n
    · exact (D.isZero_extend_X _ _ (not_mem_embeddingDownNat _ hn)).eq_of_src _ _
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, embeddingDownNat.f i = n := by
        refine ⟨(-n).toNat, ?_⟩
        rw [ComplexShape.embeddingDownNat_f]
        omega
      have hmap : inrX (extendMap f embeddingDownNat) (embeddingDownNat.f i) ≫
          (mappingCone.map _ _ (𝟙 _) _ (extend_square f g)).f (embeddingDownNat.f i) =
            (extendMap g embeddingDownNat).f (embeddingDownNat.f i) ≫
              inrX (extendMap (f ≫ g) embeddingDownNat) (embeddingDownNat.f i) := by
        rw [mappingCone.map]
        change (mappingCone.inr (extendMap f embeddingDownNat)).f _ ≫ _ =
          (extendMap g embeddingDownNat).f _ ≫
            (mappingCone.inr (extendMap (f ≫ g) embeddingDownNat)).f _
        rw [mappingCone.inr_f_desc_f, comp_f]
      have hleft := congrArg (· ≫
        (extendMap (wallRelativeConeMap f g) embeddingDownNat).f (embeddingDownNat.f i))
        (inrX_coneExtensionComparison f i)
      simp only [Category.assoc] at hleft
      rw [hleft, reassoc_of% hmap, inrX_coneExtensionComparison]
      simp only [extendMap_f _ _ rfl, Category.assoc, Iso.inv_hom_id_assoc,
        inrX_wallRelativeConeMap_assoc]

open CochainComplex CategoryTheory.Pretriangulated in
/-- The strict cone map is a chain homotopy equivalence when its target map is
a chain homotopy equivalence. This applies to arbitrary nonnegative complexes
in a preadditive category with a zero object and binary biproducts. -/
theorem wallRelativeConeMap_homotopyEquivalences (f : C ⟶ D) (e : HomotopyEquiv D P) :
    homotopyEquivalences A (ComplexShape.down ℕ) (wallRelativeConeMap f e.hom) := by
  let Q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let T := Q.mapTriangle.map (mappingCone.triangleMap _ _ (𝟙 _) _ (extend_square f e.hom))
  have h₁ : IsIso T.hom₁ := by
    change IsIso (Q.map (𝟙 _))
    rw [Q.map_id]
    infer_instance
  have h₂ : IsIso T.hom₂ :=
    (isIso_quotient_map_iff_homotopyEquivalences _).2
      ((homotopyEquivalences_extendMap_iff _ _).2 e.homotopyEquivalences_hom)
  have h₃ : IsIso T.hom₃ := isIso₃_of_isIso₁₂ T
    (HomotopyCategory.mappingCone_triangleh_distinguished _)
    (HomotopyCategory.mappingCone_triangleh_distinguished _) h₁ h₂
  change IsIso (Q.map (mappingCone.map _ _ (𝟙 _) _ (extend_square f e.hom))) at h₃
  apply (homotopyEquivalences_extendMap_iff _ embeddingDownNat).1
  apply (isIso_quotient_map_iff_homotopyEquivalences _).1
  have hC : IsIso (coneExtensionComparison f) := isIso_coneExtensionComparison f
  have hP : IsIso (coneExtensionComparison (f ≫ e.hom)) := isIso_coneExtensionComparison _
  have hh := congrArg Q.map (coneExtensionComparison_natural f e.hom)
  simp only [Q.map_comp] at hh
  change IsIso (Q.map (extendMap (wallRelativeConeMap f e.hom) embeddingDownNat))
  exact IsIso.of_isIso_fac_left hh

/-- The equivalence between the actual cones obtained by transporting the
target of `f` along `e`, with the strict square as its forward map. -/
noncomputable def wallRelativeConeHomotopyEquiv (f : C ⟶ D) (e : HomotopyEquiv D P) :
    HomotopyEquiv (homotopyCofiber f) (homotopyCofiber (f ≫ e.hom)) :=
  (wallRelativeConeMap_homotopyEquivalences f e).choose

@[simp]
theorem wallRelativeConeHomotopyEquiv_hom (f : C ⟶ D) (e : HomotopyEquiv D P) :
    (wallRelativeConeHomotopyEquiv f e).hom = wallRelativeConeMap f e.hom :=
  (wallRelativeConeMap_homotopyEquivalences f e).choose_spec

end

section

open homotopyCofiber CochainComplex

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A] [HasBinaryBiproducts A]
  {C D C' D' : ChainComplex A ℕ} {f : C ⟶ D} {f' : C' ⟶ D'}
  {a : C ⟶ C'} {b : D ⟶ D'}

private noncomputable def extendSquareHomotopy (H : Homotopy (f ≫ b) (a ≫ f')) :
    Homotopy (extendMap f embeddingDownNat ≫ extendMap b embeddingDownNat)
      (extendMap a embeddingDownNat ≫ extendMap f' embeddingDownNat) :=
  (Homotopy.ofEq (extendMap_comp _ _ _).symm).trans
    ((H.extend embeddingDownNat).trans (Homotopy.ofEq (extendMap_comp _ _ _)))

@[reassoc]
private lemma inr_coneExtensionComparison (f : C ⟶ D) :
    mappingCone.inr (extendMap f embeddingDownNat) ≫ coneExtensionComparison f =
      extendMap (inr f) embeddingDownNat := by
  change inr (extendMap f embeddingDownNat) ≫ _ = _
  rw [coneExtensionComparison, inr_desc]

set_option backward.isDefEq.respectTransparency false in
private lemma coneExtensionComparison_natural_ofHomotopy (H : Homotopy (f ≫ b) (a ≫ f')) :
    coneExtensionComparison f ≫ extendMap (wallRelativeConeMapOfHomotopy H) embeddingDownNat =
      mappingCone.mapOfHomotopy (extendSquareHomotopy H) ≫ coneExtensionComparison f' := by
  have hInr : mappingCone.inr (extendMap f embeddingDownNat) ≫
      (coneExtensionComparison f ≫ extendMap (wallRelativeConeMapOfHomotopy H) embeddingDownNat) =
      mappingCone.inr (extendMap f embeddingDownNat) ≫
        (mappingCone.mapOfHomotopy (extendSquareHomotopy H) ≫ coneExtensionComparison f') := by
    rw [inr_coneExtensionComparison_assoc, ← extendMap_comp,
      inr_wallRelativeConeMapOfHomotopy, extendMap_comp]
    rw [← Category.assoc, mappingCone.triangleMapOfHomotopy_comm₂]
    rw [Category.assoc, inr_coneExtensionComparison]
  ext n
  simp only [comp_f]
  refine (fun (k : ℤ) (hk : (ComplexShape.up ℤ).Rel n k) =>
    ext_from_X (extendMap f embeddingDownNat) k n hk ?_ ?_) (n + 1) rfl
  · by_cases hk' : ∃ i, embeddingDownNat.f i = k
    · obtain ⟨i, rfl⟩ := hk'
      have hn : embeddingDownNat.f (i + 1) = n := by
        change n + 1 = embeddingDownNat.f i at hk
        rw [ComplexShape.embeddingDownNat_f] at hk ⊢
        omega
      subst n
      have hi : (ComplexShape.down ℕ).Rel (i + 1) i := rfl
      have hi' : embeddingDownNat.f i + (-1) = embeddingDownNat.f (i + 1) := by
        simp only [ComplexShape.embeddingDownNat_f, Nat.cast_add, Nat.cast_one]
        omega
      have hmap :
          inlX (extendMap f embeddingDownNat) (embeddingDownNat.f i) (embeddingDownNat.f (i + 1))
              (embeddingDownNat.rel hi) ≫
            (mappingCone.mapOfHomotopy (extendSquareHomotopy H)).f (embeddingDownNat.f (i + 1)) =
          (extendMap a embeddingDownNat).f (embeddingDownNat.f i) ≫
              inlX (extendMap f' embeddingDownNat) (embeddingDownNat.f i)
                (embeddingDownNat.f (i + 1)) (embeddingDownNat.rel hi) +
            (extendSquareHomotopy H).hom (embeddingDownNat.f i) (embeddingDownNat.f (i + 1)) ≫
              inrX (extendMap f' embeddingDownNat) (embeddingDownNat.f (i + 1)) := by
        rw [mappingCone.mapOfHomotopy]
        change (mappingCone.inl (extendMap f embeddingDownNat)).v _ _ hi' ≫ _ =
          _ ≫ (mappingCone.inl (extendMap f' embeddingDownNat)).v _ _ hi' +
          _ ≫ (mappingCone.inr (extendMap f' embeddingDownNat)).f _
        rw [mappingCone.inl_v_desc_f]
        simp only [HomComplex.Cochain.add_v, HomComplex.Cochain.zero_cochain_comp_v,
          HomComplex.Cochain.comp_zero_cochain_v, HomComplex.Cochain.ofHom_v]
        rfl
      have hleft := congrArg (· ≫
        (extendMap (wallRelativeConeMapOfHomotopy H) embeddingDownNat).f (embeddingDownNat.f (i + 1)))
        (inlX_coneExtensionComparison f i (i + 1) hi)
      simp only [Category.assoc] at hleft
      rw [hleft, reassoc_of% hmap, Preadditive.add_comp]
      simp only [Category.assoc, inrX_coneExtensionComparison, extendMap_f _ _ rfl,
        Iso.inv_hom_id_assoc, inlX_wallRelativeConeMapOfHomotopy_assoc,
        extendSquareHomotopy, Homotopy.trans_hom, Homotopy.ofEq_hom, Pi.zero_apply,
        zero_add, add_zero, Homotopy.extend_hom_eq _ embeddingDownNat rfl rfl]
      rw [inlX_coneExtensionComparison f' i (i + 1) hi]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Preadditive.add_comp, Preadditive.comp_add]
    · exact (C.isZero_extend_X _ _ (fun i hi => hk' ⟨i, hi⟩)).eq_of_src _ _
  · simpa only [comp_f, mappingCone.inr, inr_f] using congrArg (fun m => m.f n) hInr

end

section

open CochainComplex CategoryTheory.Pretriangulated

variable {A : Type u} [Category.{v} A] [Abelian A]
  {C D C' D' : ChainComplex A ℕ} {f : C ⟶ D} {f' : C' ⟶ D'}
  {a : C ⟶ C'} {b : D ⟶ D'}

/-- The map of actual cones induced by a homotopy-commutative square is a
quasi-isomorphism when the source and target maps are quasi-isomorphisms. -/
theorem quasiIso_wallRelativeConeMapOfHomotopy (H : Homotopy (f ≫ b) (a ≫ f'))
    [QuasiIso a] [QuasiIso b] : QuasiIso (wallRelativeConeMapOfHomotopy H) := by
  let _ := HasDerivedCategory.standard A
  let Qh : HomotopyCategory A (ComplexShape.up ℤ) ⥤ DerivedCategory A := DerivedCategory.Qh
  let Q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  have hQ (K L : CochainComplex A ℤ) (g : K ⟶ L) :
      IsIso (Qh.map (Q.map g)) ↔ QuasiIso g :=
    (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso A) g).trans
      (DerivedCategory.isIso_Q_map_iff_quasiIso A g)
  let T := Qh.mapTriangle.map (mappingCone.trianglehMapOfHomotopy (extendSquareHomotopy H))
  have h₁ : IsIso T.hom₁ := (hQ _ _ _).2 inferInstance
  have h₂ : IsIso T.hom₂ := (hQ _ _ _).2 inferInstance
  have h₃ : IsIso T.hom₃ := isIso₃_of_isIso₁₂ T
    (Qh.map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished _))
    (Qh.map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished _)) h₁ h₂
  have : QuasiIso (mappingCone.mapOfHomotopy (extendSquareHomotopy H)) := (hQ _ _ _).1 h₃
  have := isIso_coneExtensionComparison f
  have := isIso_coneExtensionComparison f'
  apply (quasiIso_extendMap_iff _ embeddingDownNat).1
  have : QuasiIso (coneExtensionComparison f ≫
      extendMap (wallRelativeConeMapOfHomotopy H) embeddingDownNat) := by
    rw [coneExtensionComparison_natural_ofHomotopy]
    infer_instance
  exact quasiIso_of_comp_left (coneExtensionComparison f) _

end

/-
The cohomological degree corresponding to chain degree `j` is `-j`.
The connecting map therefore goes from cone homology in chain degree `j`
to source homology in chain degree `j - 1`, with zero target for `j = 0`.
-/
section

open CochainComplex CategoryTheory.Pretriangulated

variable {A : Type u} [Category.{v} A] [Abelian A] {C D : ChainComplex A ℕ}

local notation "Q" => HomotopyCategory.quotient A (ComplexShape.up ℤ)
local notation "H" => HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) 0

private noncomputable def extendedHomologyIso (K : ChainComplex A ℕ) (j : ℕ) :
    ((H).shift (-(j : ℤ))).obj ((Q).obj (K.extend embeddingDownNat)) ≅ K.homology j :=
  (HomotopyCategory.homologyFunctorFactors A (ComplexShape.up ℤ) (-(j : ℤ))).app _ ≪≫
    K.extendHomologyIso embeddingDownNat rfl

private lemma extendedHomologyIso_naturality (f : C ⟶ D) (j : ℕ) :
    ((H).shift (-(j : ℤ))).map ((Q).map (extendMap f embeddingDownNat)) ≫
        (extendedHomologyIso D j).hom =
      (extendedHomologyIso C j).hom ≫ homologyMap f j := by
  let P := HomotopyCategory.homologyFunctorFactors A (ComplexShape.up ℤ) (-(j : ℤ))
  let g := extendMap f embeddingDownNat
  have hj : embeddingDownNat.f j = -(j : ℤ) := rfl
  change ((Q) ⋙ HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) (-(j : ℤ))).map g ≫
      (P.hom.app _ ≫ (D.extendHomologyIso embeddingDownNat hj).hom) =
    (P.hom.app _ ≫ (C.extendHomologyIso embeddingDownNat hj).hom) ≫ homologyMap f j
  rw [Category.assoc, P.hom.naturality_assoc]
  exact congrArg (P.hom.app _ ≫ ·) (extendHomologyIso_hom_naturality f embeddingDownNat hj)

private theorem wallConeHomologyOfPrecedingMono (f : C ⟶ D) (j : ℕ)
    (hPrev : ∀ k, k + 1 = j → Mono (homologyMap f k)) :
    (Epi (homologyMap f j) → IsZero ((homotopyCofiber f).homology j)) ∧
      (IsZero (C.homology j) → IsIso (homologyMap (homotopyCofiber.inr f) j)) := by
  let f' := extendMap f embeddingDownNat
  let T := (Q).mapTriangle.obj (mappingCone.triangle f')
  have hT : T ∈ distTriang _ := HomotopyCategory.mappingCone_triangleh_distinguished f'
  let n : ℤ := -(j : ℤ)
  let δ := (H).homologySequenceδ T n (n + 1) rfl
  have hδ : δ = 0 := by
    by_cases hj : j = 0
    · subst j
      have hz := C.extend_exactAt embeddingDownNat 1 (not_mem_embeddingDownNat 1 (by decide))
      have hz' : IsZero (((H).shift (1 : ℤ)).obj T.obj₁) :=
        ((exactAt_iff_isZero_homology _ _).1 hz).of_iso
          ((HomotopyCategory.homologyFunctorFactors A (ComplexShape.up ℤ) 1).app _)
      exact hz'.eq_of_tgt _ _
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      have hn : n + 1 = -(k : ℤ) := by dsimp [n]; omega
      have hMono : Mono (((H).shift (n + 1)).map T.mor₁) := by
        rw [hn]
        let := hPrev k rfl
        have h := extendedHomologyIso_naturality f k
        change ((H).shift (-(k : ℤ))).map T.mor₁ ≫ _ = _ at h
        exact mono_of_mono_fac h
      exact ((H).homologySequence_mono_shift_map_mor₁_iff T hT n (n + 1) rfl).1 hMono
  let := isIso_coneExtensionComparison f
  let e := ((H).shift n).mapIso ((Q).mapIso (asIso (coneExtensionComparison f))) ≪≫
    extendedHomologyIso (homotopyCofiber f) j
  have hInr : ((H).shift n).map T.mor₂ ≫ e.hom =
      (extendedHomologyIso D j).hom ≫ homologyMap (homotopyCofiber.inr f) j := by
    change ((H).shift n).map ((Q).map (mappingCone.inr f')) ≫
      (((H).shift n).map ((Q).map (coneExtensionComparison f)) ≫ _) = _
    rw [← Functor.map_comp_assoc, ← Functor.map_comp, inr_coneExtensionComparison]
    exact extendedHomologyIso_naturality _ j
  constructor
  · intro hf
    have hEpi : Epi (((H).shift n).map T.mor₁) := by
      have h := extendedHomologyIso_naturality f j
      change ((H).shift n).map T.mor₁ ≫ _ = _ at h
      rw [(extendedHomologyIso D j).eq_comp_inv.2 h]
      infer_instance
    have hZero := ((H).homologySequence_epi_shift_map_mor₁_iff T hT n).1 hEpi
    exact (((H).homologySequence_exact₃ T hT n (n + 1) rfl).isZero_of_both_zeros
      hZero hδ).of_iso e.symm
  · intro hC
    have hZero : ((H).shift n).map T.mor₁ = 0 :=
      (hC.of_iso (extendedHomologyIso C j)).eq_of_src _ _
    let := ((H).homologySequence_mono_shift_map_mor₂_iff T hT n).2 hZero
    let := ((H).homologySequence_epi_shift_map_mor₂_iff T hT n (n + 1) rfl).2 hδ
    let := isIso_of_mono_of_epi (((H).shift n).map T.mor₂)
    exact IsIso.of_isIso_fac_left hInr.symm

variable {F : A} {m : ℕ}

variable (f : (single A (ComplexShape.down ℕ) m).obj F ⟶ D)

private lemma stalkHomologyMap_mono (hf : IsIso (homologyMap f m)) (k : ℕ) :
    Mono (homologyMap f k) := by
  by_cases hk : k = m
  · subst k
    infer_instance
  · exact (isZero_single_obj_homology (ComplexShape.down ℕ) m F k hk).mono _

/-- A basis attachment kills homology in the degree of the source stalk. -/
theorem isZero_homology_wallStalkCone (hf : IsIso (homologyMap f m)) :
    IsZero ((homotopyCofiber f).homology m) :=
  (wallConeHomologyOfPrecedingMono f m (fun k _ ↦ stalkHomologyMap_mono f hf k)).1
    (by let := hf; infer_instance)

/-- The canonical inclusion induces an isomorphism in every other degree,
including the degree immediately above the attached stalk. -/
theorem isIso_homologyMap_inr_wallStalkCone (hf : IsIso (homologyMap f m))
    (j : ℕ) (hj : j ≠ m) : IsIso (homologyMap (homotopyCofiber.inr f) j) :=
  (wallConeHomologyOfPrecedingMono f j (fun k _ ↦ stalkHomologyMap_mono f hf k)).2
    (isZero_single_obj_homology (ComplexShape.down ℕ) m F j hj)

/-- Attaching a basis in the only degree with homology makes the cone acyclic. -/
theorem acyclic_wallStalkCone (hf : IsIso (homologyMap f m))
    (hD : ∀ j, j ≠ m → IsZero (D.homology j)) : (homotopyCofiber f).Acyclic := by
  intro j
  rw [exactAt_iff_isZero_homology]
  by_cases hj : j = m
  · subst j
    exact isZero_homology_wallStalkCone f hf
  · let := isIso_homologyMap_inr_wallStalkCone f hf j hj
    exact (hD j hj).of_iso (asIso (homologyMap (homotopyCofiber.inr f) j)).symm

end

/-- Extension by zero along an embedding of complex shapes preserves short exact sequences. -/
private theorem shortExact_map_extendFunctor {A ι ι' : Type*} [Category* A] [Abelian A]
    {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
    {S : ShortComplex (HomologicalComplex A c)} (hS : S.ShortExact) :
    (S.map (e.extendFunctor A)).ShortExact := by
  apply (shortExact_iff_degreewise_shortExact _).mpr
  intro j
  by_cases! hj : ∃ i, e.f i = j
  · obtain ⟨i, hi⟩ := hj
    rw [← ShortComplex.map_comp]
    exact ShortComplex.shortExact_of_iso (S.mapNatIso (e.extendFunctorCompEvalIso A hi)).symm
      ((shortExact_iff_degreewise_shortExact S).mp hS i)
  · exact ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_isZero_X₂ _ (S.X₂.isZero_extend_X e j hj))
      ((S.X₁.isZero_extend_X e j hj).mono _)
      ((S.X₃.isZero_extend_X e j hj).epi _)

section

variable {A : Type u} [Category.{v} A] [Abelian A] (S : ShortComplex (ChainComplex A ℕ))

/-- The canonical map from the relative cone of a short complex to its third term. -/
noncomputable def wallRelativeConeToCokernel : homotopyCofiber S.f ⟶ S.X₃ :=
  homotopyCofiber.desc S.f S.g (Homotopy.ofEq S.zero)

@[reassoc (attr := simp)]
theorem inr_wallRelativeConeToCokernel :
    homotopyCofiber.inr S.f ≫ wallRelativeConeToCokernel S = S.g :=
  homotopyCofiber.inr_desc _ _ _

open homotopyCofiber CochainComplex in
set_option backward.isDefEq.respectTransparency false in
private lemma coneExtensionComparison_toCokernel :
    coneExtensionComparison S.f ≫ extendMap (wallRelativeConeToCokernel S) embeddingDownNat =
      mappingCone.descShortComplex (S.map (embeddingDownNat.extendFunctor A)) := by
  let S' := S.map (embeddingDownNat.extendFunctor A)
  have hInr : inr (extendMap S.f embeddingDownNat) ≫ coneExtensionComparison S.f ≫
      extendMap (wallRelativeConeToCokernel S) embeddingDownNat =
        extendMap S.g embeddingDownNat := by
    rw [← Category.assoc, coneExtensionComparison, inr_desc, ← extendMap_comp,
      inr_wallRelativeConeToCokernel]
  ext n
  simp only [comp_f]
  refine (fun (k : ℤ) (hk : (ComplexShape.up ℤ).Rel n k) =>
    ext_from_X (extendMap S.f embeddingDownNat) k n hk ?_ ?_) (n + 1) rfl
  · by_cases hk' : ∃ i, embeddingDownNat.f i = k
    · obtain ⟨i, rfl⟩ := hk'
      have hn : embeddingDownNat.f (i + 1) = n := by
        change n + 1 = embeddingDownNat.f i at hk
        rw [ComplexShape.embeddingDownNat_f] at hk ⊢
        omega
      subst n
      have hi : (ComplexShape.down ℕ).Rel (i + 1) i := rfl
      have hleft := congrArg (· ≫
        (extendMap (wallRelativeConeToCokernel S) embeddingDownNat).f
          (embeddingDownNat.f (i + 1))) (inlX_coneExtensionComparison S.f i (i + 1) hi)
      simp only [Category.assoc] at hleft
      rw [hleft]
      simp only [extendMap_f _ _ rfl, Iso.inv_hom_id_assoc, wallRelativeConeToCokernel,
        inlX_desc_f_assoc, Homotopy.ofEq_hom, Pi.zero_apply, zero_comp, comp_zero]
      have hi' : embeddingDownNat.f i + (-1) = embeddingDownNat.f (i + 1) := by
        simp only [ComplexShape.embeddingDownNat_f, Nat.cast_add, Nat.cast_one]
        omega
      exact (mappingCone.inl_v_descShortComplex_f S' _ _ hi').symm
    · exact (S.X₁.isZero_extend_X _ _ (fun i hi => hk' ⟨i, hi⟩)).eq_of_src _ _
  · change (inr (extendMap S.f embeddingDownNat)).f n ≫ _ =
      (mappingCone.inr S'.f).f n ≫ (mappingCone.descShortComplex S').f n
    rw [mappingCone.inr_f_descShortComplex_f]
    change _ = (extendMap S.g embeddingDownNat).f n
    simpa only [comp_f] using congrArg (fun m => m.f n) hInr

/-- For a short exact sequence of nonnegative chain complexes, the canonical
map from the cone of its first map to its third term is a quasi-isomorphism. -/
theorem quasiIso_wallRelativeConeToCokernel (hS : S.ShortExact) :
    QuasiIso (wallRelativeConeToCokernel S) := by
  apply (quasiIso_extendMap_iff _ embeddingDownNat).1
  have := isIso_coneExtensionComparison S.f
  have : QuasiIso (coneExtensionComparison S.f ≫
      extendMap (wallRelativeConeToCokernel S) embeddingDownNat) := by
    rw [coneExtensionComparison_toCokernel]
    exact CochainComplex.mappingCone.quasiIso_descShortComplex
      (shortExact_map_extendFunctor embeddingDownNat hS)
  exact quasiIso_of_comp_left (coneExtensionComparison S.f) _

end

end HigherToposTheory
