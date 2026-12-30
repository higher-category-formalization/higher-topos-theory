module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Additive

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HigherToposTheory

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D]

local notation "emb" => ComplexShape.embeddingUpNat

private theorem outside_range (j : ℤ) (h : ¬ 0 ≤ j) (n : ℕ) : (emb).f n ≠ j := by
  change (n : ℤ) ≠ j
  omega

private def extendMapSectionsAt (F : C ⥤ D) [F.Additive] (K : CochainComplex C ℕ) :
    ∀ j : ℤ, ((F.mapHomologicalComplex (.up ℤ)).obj (K.extend emb)).X j ≅
      (((F.mapHomologicalComplex (.up ℕ)).obj K).extend emb).X j
  | .ofNat n =>
    F.mapIso (K.extendXIso emb (i := n) rfl) ≪≫
      (((F.mapHomologicalComplex (.up ℕ)).obj K).extendXIso emb (i := n) rfl).symm
  | .negSucc n =>
    let h := outside_range (.negSucc n) (by omega)
    (F.map_isZero (K.isZero_extend_X emb _ h)).iso
      (((F.mapHomologicalComplex (.up ℕ)).obj K).isZero_extend_X emb _ h)

private theorem extendMapSectionsAt_nat (F : C ⥤ D) [F.Additive] (K : CochainComplex C ℕ) (n : ℕ) :
    extendMapSectionsAt F K (n : ℤ) =
      F.mapIso (K.extendXIso emb (i := n) rfl) ≪≫
        (((F.mapHomologicalComplex (.up ℕ)).obj K).extendXIso emb (i := n) rfl).symm :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Extending a nonnegative cochain complex by zero commutes with additive
functors, using the actual component maps on every nonnegative degree. -/
def extendMapSectionsIso (F : C ⥤ D) [F.Additive] (K : CochainComplex C ℕ) :
    (F.mapHomologicalComplex (.up ℤ)).obj (K.extend emb) ≅
      ((F.mapHomologicalComplex (.up ℕ)).obj K).extend emb :=
  HomologicalComplex.Hom.isoOfComponents (extendMapSectionsAt F K) (by
    intro i j hij
    by_cases hi : 0 ≤ i
    · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      have hj : 0 ≤ j := by
        change (a : ℤ) + 1 = j at hij
        omega
      obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      have ha : (emb).f a = (a : ℤ) := rfl
      have hb : (emb).f b = (b : ℤ) := rfl
      simp only [extendMapSectionsAt_nat, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
        Functor.mapHomologicalComplex_obj_d]
      rw [extend_d_eq K emb ha hb,
        extend_d_eq ((F.mapHomologicalComplex (.up ℕ)).obj K) emb ha hb]
      simp only [Functor.mapHomologicalComplex_obj_d, Functor.map_comp, Category.assoc,
        Iso.inv_hom_id_assoc]
      rw [← F.map_comp_assoc (K.extendXIso emb hb).inv (K.extendXIso emb hb).hom,
        Iso.inv_hom_id, F.map_id, Category.id_comp]
    · exact (F.map_isZero (K.isZero_extend_X emb i (outside_range i hi))).eq_of_src _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism between the two extensions is natural on cochain maps. -/
theorem extendMapSectionsIso_natural (F : C ⥤ D) [F.Additive] {K L : CochainComplex C ℕ}
    (f : K ⟶ L) :
    (F.mapHomologicalComplex (.up ℤ)).map (extendMap f emb) ≫ (extendMapSectionsIso F L).hom =
      (extendMapSectionsIso F K).hom ≫ extendMap ((F.mapHomologicalComplex (.up ℕ)).map f) emb := by
  ext j : 1
  by_cases hj : 0 ≤ j
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have ha : (emb).f a = (a : ℤ) := rfl
    simp only [comp_f, Functor.mapHomologicalComplex_map_f, extendMapSectionsIso,
      HomologicalComplex.Hom.isoOfComponents_hom_f, extendMapSectionsAt_nat, Iso.trans_hom,
      Iso.symm_hom, Functor.mapIso_hom]
    rw [extendMap_f f emb ha, extendMap_f ((F.mapHomologicalComplex (.up ℕ)).map f) emb ha]
    simp only [Functor.mapHomologicalComplex_map_f, Functor.map_comp, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [← F.map_comp_assoc (L.extendXIso emb ha).inv (L.extendXIso emb ha).hom,
      Iso.inv_hom_id, F.map_id, Category.id_comp]
  · exact (F.map_isZero (K.isZero_extend_X emb j (outside_range j hj))).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
/-- The extension comparison respects natural transformations of the additive
functors, including the ordinary transformation for open restriction. -/
theorem extendMapSectionsIso_natural_functor {F G : C ⥤ D} [F.Additive] [G.Additive]
    (τ : F ⟶ G) (K : CochainComplex C ℕ) :
    (τ.mapHomologicalComplex (.up ℤ)).app (K.extend emb) ≫ (extendMapSectionsIso G K).hom =
      (extendMapSectionsIso F K).hom ≫ extendMap ((τ.mapHomologicalComplex (.up ℕ)).app K) emb := by
  ext j : 1
  by_cases hj : 0 ≤ j
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have ha : (emb).f a = (a : ℤ) := rfl
    simp only [comp_f, NatTrans.mapHomologicalComplex_app_f, extendMapSectionsIso,
      HomologicalComplex.Hom.isoOfComponents_hom_f, extendMapSectionsAt_nat, Iso.trans_hom,
      Iso.symm_hom, Functor.mapIso_hom]
    rw [extendMap_f ((τ.mapHomologicalComplex (.up ℕ)).app K) emb ha]
    simp only [NatTrans.mapHomologicalComplex_app_f, Category.assoc, Iso.inv_hom_id_assoc]
    exact (τ.naturality_assoc (K.extendXIso emb ha).hom _).symm
  · exact (F.map_isZero (K.isZero_extend_X emb j (outside_range j hj))).eq_of_src _ _

end HigherToposTheory
