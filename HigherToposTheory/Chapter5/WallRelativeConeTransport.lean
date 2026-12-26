module

public import Mathlib.Algebra.Homology.HomotopyCofiber

import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# Transport of the relative chain cone

For the algebraic step in Wall's finiteness argument used in HTT Remark 5.4.1.6,
replacing the target chains by a chain homotopy equivalent model preserves the
chain homotopy type of the actual relative cone.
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

end HigherToposTheory
