module

public import HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies
public import HigherToposTheory.Chapter4.EnrichedCompositionTriangle
import LeanFormalizations.Quasicategories.EnrichedJoinExtension

/-!
# Families of enriched composites in the coherent nerve

The product of two walking arrows has a coherent-nerve triangle on the three
ordered corners. Its long Hom is the product of the two parameter simplicial
sets. Evaluating the triangle in any simplicial category gives enriched
composition on that long edge.
-/

public section

open CategoryTheory EnrichedCategory CartesianMonoidalCategory Limits MonoidalCategory Opposite
open LeanFormalizations.Quasicategories
open HigherToposTheory.EnrichedCompositionTriangle (Label)
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

local notation "N" => simplicialNerveFunctor
local notation "vtx" => coherentNerveVertexEquiv

private theorem enrichedPostcomp_injective {A B : SmallSimplicialCategory.{u}}
    {D : Type u} [EnrichedCategory SSet.{u} D] (F : A ⟶ B)
    (ho : Function.Injective F.obj) (hh : ∀ x y, IsIso (F.map x y)) :
    Function.Injective (fun g : EnrichedFunctor SSet.{u} D A ↦ g.comp SSet.{u} F) := by
  intro g h e
  exact (existsUnique_enrichedFactor F ho hh (g.comp SSet.{u} F)
    (fun d ↦ ⟨g.obj d, rfl⟩)).unique rfl e.symm

private theorem nerve_mono_of_enrichedFullyFaithful_injective {A B : SmallSimplicialCategory.{u}}
    (F : A ⟶ B) (ho : Function.Injective F.obj) (hh : ∀ x y, IsIso (F.map x y)) :
    Mono ((N).map F) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  exact (CategoryTheory.mono_iff_injective _).2 (enrichedPostcomp_injective F ho hh)

set_option backward.isDefEq.respectTransparency false in
private theorem nerve_factor_of_vertices {A B : SmallSimplicialCategory.{u}}
    (F : A ⟶ B) (ho : Function.Injective F.obj) (hh : ∀ x y, IsIso (F.map x y))
    {T : SSet.{u}} (t : T ⟶ (N).obj B)
    (ht : ∀ a : T _⦋0⦌, (vtx B) (t.app (op ⦋0⦌) a) ∈ Set.range F.obj) :
    ∃ r : T ⟶ (N).obj A, r ≫ (N).map F = t := by
  have lifts (d : SimplexCategoryᵒᵖ) (a : T.obj d) :
      ∃ g : ((N).obj A).obj d, ((N).map F).app d g = t.app d a := by
    let f : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) B :=
      t.app d a
    have hf (i : SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) : f.obj i ∈ Set.range F.obj := by
      let j := (SimplexCategory.const ⦋0⦌ d.unop i.as.down).op
      have hv := ht (T.map j a)
      rw [NatTrans.naturality_apply t] at hv
      rw [coherentNerveVertexEquiv_eval] at hv
      exact hv
    obtain ⟨g, hg, -⟩ := existsUnique_enrichedFactor F ho hh f hf
    exact ⟨g, hg⟩
  let l d (a : T.obj d) := (lifts d a).choose
  have h (d : SimplexCategoryᵒᵖ) (a : T.obj d) :
      ((N).map F).app d (l d a) = t.app d a := (lifts d a).choose_spec
  refine ⟨{ app := fun d ↦ ↾l d, naturality := ?_ }, ?_⟩
  · intro d e k
    apply ConcreteCategory.hom_ext
    intro a
    apply enrichedPostcomp_injective F ho hh
    change ((N).map F).app e (l e (T.map k a)) = ((N).map F).app e (((N).obj A).map k (l d a))
    rw [h, NatTrans.naturality_apply t, NatTrans.naturality_apply ((N).map F), h]
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    exact h d

private abbrev W := SimplicialWalkingArrow.asSCat
private abbrev src := SimplicialWalkingArrow.source
private abbrev tgt := SimplicialWalkingArrow.target
private abbrev prodCat := SimplicialCategoryProduct.obj
private abbrev pr₁ := SimplicialCategoryProduct.π₁
private abbrev pr₂ := SimplicialCategoryProduct.π₂

private def productTriangle (P Q : SSet.{u}) :
    (P ⊗ Q) ⊗ Δ[2] ⟶ (N).obj (EnrichedCompositionTriangle.product P Q) :=
  lift ((fst P Q ⊗ₘ SSet.stdSimplex.σ (1 : Fin 2)) ≫ coherentHomCylinder (C := W P) (src P) (tgt P))
    ((snd P Q ⊗ₘ SSet.stdSimplex.σ (0 : Fin 2)) ≫ coherentHomCylinder (C := W Q) (src Q) (tgt Q)) ≫
      (coherentNerveProductIso (W P) (W Q)).hom

private theorem productTriangle_first (P Q : SSet.{u}) :
    productTriangle P Q ≫ (N).map (pr₁ (W P) (W Q)) =
      (fst P Q ⊗ₘ SSet.stdSimplex.σ (1 : Fin 2)) ≫ coherentHomCylinder (C := W P) (src P) (tgt P) := by
  rw [productTriangle, Category.assoc, coherentNerveProductIso_π₁, lift_fst]

private theorem productTriangle_second (P Q : SSet.{u}) :
    productTriangle P Q ≫ (N).map (pr₂ (W P) (W Q)) =
      (snd P Q ⊗ₘ SSet.stdSimplex.σ (0 : Fin 2)) ≫ coherentHomCylinder (C := W Q) (src Q) (tgt Q) := by
  rw [productTriangle, Category.assoc, coherentNerveProductIso_π₂, lift_snd]

private theorem homCylinder_atZero {C : SmallSimplicialCategory.{u}}
    (X Y : C) (k : (X ⟶[SSet.{u}] Y) _⦋0⦌) :
    (coherentHomCylinder X Y).app (op ⦋0⦌) (k, SSet.stdSimplex.obj₀Equiv.symm 0) =
      (vtx C).symm X := by
  have h := ConcreteCategory.congr_hom (congr_app (coherentHomCylinder_zero X Y) (op ⦋0⦌)) k
  change (coherentHomCylinder X Y).app (op ⦋0⦌) (k, SSet.stdSimplex.obj₀Equiv.symm 0) =
    (SSet.const ((vtx C).symm X)).app (op ⦋0⦌) k at h
  simpa [SSet.const_app, SimplexCategory.const_eq_id] using h

private theorem homCylinder_atOne {C : SmallSimplicialCategory.{u}}
    (X Y : C) (k : (X ⟶[SSet.{u}] Y) _⦋0⦌) :
    (coherentHomCylinder X Y).app (op ⦋0⦌) (k, SSet.stdSimplex.obj₀Equiv.symm 1) =
      (vtx C).symm Y := by
  have h := ConcreteCategory.congr_hom (congr_app (coherentHomCylinder_one X Y) (op ⦋0⦌)) k
  change (coherentHomCylinder X Y).app (op ⦋0⦌) (k, SSet.stdSimplex.obj₀Equiv.symm 1) =
    (SSet.const ((vtx C).symm Y)).app (op ⦋0⦌) k at h
  simpa [SSet.const_app, SimplexCategory.const_eq_id] using h

set_option backward.isDefEq.respectTransparency false in
private theorem productTriangle_vertices (P Q : SSet.{u}) (z : ((P ⊗ Q) ⊗ Δ[2]) _⦋0⦌) :
    (vtx (EnrichedCompositionTriangle.product P Q)) ((productTriangle P Q).app (op ⦋0⦌) z) ∈
      Set.range (EnrichedCompositionTriangle.incl P Q).obj := by
  let v := (vtx (EnrichedCompositionTriangle.product P Q)) ((productTriangle P Q).app (op ⦋0⦌) z)
  have h₁ : v.1 = (vtx (W P)) ((coherentHomCylinder (C := W P) (src P) (tgt P)).app (op ⦋0⦌)
        (z.1.1, (SSet.stdSimplex.σ (1 : Fin 2)).app (op ⦋0⦌) z.2)) := by
    have h := (coherentNerveVertexEquiv_naturality (pr₁ (W P) (W Q))
      ((productTriangle P Q).app (op ⦋0⦌) z)).symm
    change v.1 = (vtx (W P))
      ((productTriangle P Q ≫ (N).map (pr₁ (W P) (W Q))).app (op ⦋0⦌) z) at h
    rw [productTriangle_first] at h
    exact h
  have h₂ : v.2 = (vtx (W Q)) ((coherentHomCylinder (C := W Q) (src Q) (tgt Q)).app (op ⦋0⦌)
        (z.1.2, (SSet.stdSimplex.σ (0 : Fin 2)).app (op ⦋0⦌) z.2)) := by
    have h := (coherentNerveVertexEquiv_naturality (pr₂ (W P) (W Q))
      ((productTriangle P Q).app (op ⦋0⦌) z)).symm
    change v.2 = (vtx (W Q))
      ((productTriangle P Q ≫ (N).map (pr₂ (W P) (W Q))).app (op ⦋0⦌) z) at h
    rw [productTriangle_second] at h
    exact h
  obtain ⟨i, hi⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective z.2
  rw [← hi] at h₁ h₂
  change v ∈ Set.range _
  rw [← (Prod.eta v), h₁, h₂]
  fin_cases i
  · exact ⟨Label.first, by
      change (src P, src Q) =
        ((vtx (W P)) ((coherentHomCylinder (C := W P) (src P) (tgt P)).app (op ⦋0⦌)
          (z.1.1, SSet.stdSimplex.obj₀Equiv.symm 0)),
         (vtx (W Q)) ((coherentHomCylinder (C := W Q) (src Q) (tgt Q)).app (op ⦋0⦌)
          (z.1.2, SSet.stdSimplex.obj₀Equiv.symm 0)))
      rw [homCylinder_atZero (C := W P) (src P) (tgt P) z.1.1,
        homCylinder_atZero (C := W Q) (src Q) (tgt Q) z.1.2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩
  · exact ⟨Label.middle, by
      change (tgt P, src Q) =
        ((vtx (W P)) ((coherentHomCylinder (C := W P) (src P) (tgt P)).app (op ⦋0⦌)
          (z.1.1, SSet.stdSimplex.obj₀Equiv.symm 1)),
         (vtx (W Q)) ((coherentHomCylinder (C := W Q) (src Q) (tgt Q)).app (op ⦋0⦌)
          (z.1.2, SSet.stdSimplex.obj₀Equiv.symm 0)))
      rw [homCylinder_atOne (C := W P) (src P) (tgt P) z.1.1,
        homCylinder_atZero (C := W Q) (src Q) (tgt Q) z.1.2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩
  · exact ⟨Label.last, by
      change (tgt P, tgt Q) =
        ((vtx (W P)) ((coherentHomCylinder (C := W P) (src P) (tgt P)).app (op ⦋0⦌)
          (z.1.1, SSet.stdSimplex.obj₀Equiv.symm 1)),
         (vtx (W Q)) ((coherentHomCylinder (C := W Q) (src Q) (tgt Q)).app (op ⦋0⦌)
          (z.1.2, SSet.stdSimplex.obj₀Equiv.symm 1)))
      rw [homCylinder_atOne (C := W P) (src P) (tgt P) z.1.1,
        homCylinder_atOne (C := W Q) (src Q) (tgt Q) z.1.2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩

private theorem exists_triangleFactor (P Q : SSet.{u}) :
    ∃ t : (P ⊗ Q) ⊗ Δ[2] ⟶ (N).obj (EnrichedCompositionTriangle.obj P Q),
      t ≫ (N).map (EnrichedCompositionTriangle.incl P Q) = productTriangle P Q :=
  nerve_factor_of_vertices _ (EnrichedCompositionTriangle.incl_injective P Q)
    (fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _))) (productTriangle P Q) (productTriangle_vertices P Q)

private def liftedTriangle (P Q : SSet.{u}) :
    (P ⊗ Q) ⊗ Δ[2] ⟶ (N).obj (EnrichedCompositionTriangle.obj P Q) :=
  (exists_triangleFactor P Q).choose

@[reassoc]
private theorem liftedTriangle_spec (P Q : SSet.{u}) :
    liftedTriangle P Q ≫ (N).map (EnrichedCompositionTriangle.incl P Q) = productTriangle P Q :=
  (exists_triangleFactor P Q).choose_spec

private theorem product_hom_ext {T : SSet.{u}} {A B : SmallSimplicialCategory.{u}}
    {f g : T ⟶ (N).obj (prodCat A B)}
    (h₁ : f ≫ (N).map (pr₁ A B) = g ≫ (N).map (pr₁ A B))
    (h₂ : f ≫ (N).map (pr₂ A B) = g ≫ (N).map (pr₂ A B)) : f = g := by
  let e := coherentNerveProductIso A B
  have he₁ : e.inv ≫ fst _ _ = (N).map (pr₁ A B) :=
    e.inv_comp_eq.mpr (coherentNerveProductIso_π₁ _ _).symm
  have he₂ : e.inv ≫ snd _ _ = (N).map (pr₂ A B) :=
    e.inv_comp_eq.mpr (coherentNerveProductIso_π₂ _ _).symm
  apply (cancel_mono e.inv).1
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [Category.assoc, he₁] using h₁
  · simpa only [Category.assoc, he₂] using h₂

private theorem phaseFace_id (i : Fin 3) (j : Fin 2)
    (h : SimplexCategory.δ i ≫ SimplexCategory.σ j = 𝟙 ⦋1⦌) :
    SSet.stdSimplex.δ.{u} i ≫ SSet.stdSimplex.σ j = 𝟙 (Δ[1] : SSet.{u}) := by
  change SSet.stdSimplex.map (SimplexCategory.δ i) ≫ SSet.stdSimplex.map (SimplexCategory.σ j) = _
  rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_id]

private theorem phaseFace_zero :
    SSet.stdSimplex.δ.{u} (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply SSet.stdSimplex.ext
  intro i
  change (SimplexCategory.σ (0 : Fin 2)).toOrderHom
    ((SimplexCategory.δ (2 : Fin 3)).toOrderHom (z i)) = 0
  have h (j : Fin 2) : (SimplexCategory.σ (0 : Fin 2)).toOrderHom
      ((SimplexCategory.δ (2 : Fin 3)).toOrderHom j) = 0 := by fin_cases j <;> rfl
  exact h (z i)

private theorem phaseFace_one :
    SSet.stdSimplex.δ.{u} (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply SSet.stdSimplex.ext
  intro i
  change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
    ((SimplexCategory.δ (0 : Fin 3)).toOrderHom (z i)) = 1
  have h (j : Fin 2) : (SimplexCategory.σ (1 : Fin 2)).toOrderHom
      ((SimplexCategory.δ (0 : Fin 3)).toOrderHom j) = 1 := by fin_cases j <;> rfl
  exact h (z i)

private theorem cylinder_const_time_zero {T : SSet.{u}} {C : SmallSimplicialCategory.{u}} (X Y : C)
    (f : T ⟶ (X ⟶[SSet.{u}] Y)) :
    (f ⊗ₘ SSet.const (X := Δ[1]) (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ coherentHomCylinder X Y =
      SSet.const ((vtx C).symm X) := by
  have h : (f ⊗ₘ SSet.const (X := Δ[1]) (SSet.stdSimplex.obj₀Equiv.symm 0)) =
      (fst T Δ[1] ≫ f) ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h, Category.assoc, coherentHomCylinder_zero, SSet.comp_const]

private theorem cylinder_const_time_one {T : SSet.{u}} {C : SmallSimplicialCategory.{u}} (X Y : C)
    (f : T ⟶ (X ⟶[SSet.{u}] Y)) :
    (f ⊗ₘ SSet.const (X := Δ[1]) (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ coherentHomCylinder X Y =
      SSet.const ((vtx C).symm Y) := by
  have h : (f ⊗ₘ SSet.const (X := Δ[1]) (SSet.stdSimplex.obj₀Equiv.symm 1)) =
      (fst T Δ[1] ≫ f) ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h, Category.assoc, coherentHomCylinder_one, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
private theorem face_productTriangle_first (P Q : SSet.{u}) (i : Fin 3) :
    ((P ⊗ Q) ◁ SSet.stdSimplex.δ i) ≫ productTriangle P Q ≫ (N).map (pr₁ (W P) (W Q)) =
      (fst P Q ⊗ₘ (SSet.stdSimplex.δ i ≫ SSet.stdSimplex.σ (1 : Fin 2))) ≫
        coherentHomCylinder (C := W P) (src P) (tgt P) := by
  rw [productTriangle_first, ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem face_productTriangle_second (P Q : SSet.{u}) (i : Fin 3) :
    ((P ⊗ Q) ◁ SSet.stdSimplex.δ i) ≫ productTriangle P Q ≫ (N).map (pr₂ (W P) (W Q)) =
      (snd P Q ⊗ₘ (SSet.stdSimplex.δ i ≫ SSet.stdSimplex.σ (0 : Fin 2))) ≫
        coherentHomCylinder (C := W Q) (src Q) (tgt Q) := by
  rw [productTriangle_second, ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp]

private abbrev E := EnrichedCompositionTriangle.obj
private abbrev incl := EnrichedCompositionTriangle.incl

set_option backward.isDefEq.respectTransparency false in
private theorem projected_edge_first {P Q : SSet.{u}} {a b : E P Q}
    (k : P ⊗ Q ⟶ (a ⟶[SSet.{u}] b)) :
    (k ▷ Δ[1]) ≫ coherentHomCylinder a b ≫ (N).map (incl P Q) ≫ (N).map (pr₁ (W P) (W Q)) =
      ((k ≫ fst _ _) ▷ Δ[1]) ≫
        coherentHomCylinder (EnrichedCompositionTriangle.corner P Q a).1
          (EnrichedCompositionTriangle.corner P Q b).1 := by
  rw [← Functor.map_comp, ← coherentHomCylinder_naturality,
    ← comp_whiskerRight_assoc]
  change ((k ≫ (𝟙 _ ≫ fst _ _)) ▷ Δ[1]) ≫ _ = _
  rw [Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem projected_edge_second {P Q : SSet.{u}} {a b : E P Q}
    (k : P ⊗ Q ⟶ (a ⟶[SSet.{u}] b)) :
    (k ▷ Δ[1]) ≫ coherentHomCylinder a b ≫ (N).map (incl P Q) ≫ (N).map (pr₂ (W P) (W Q)) =
      ((k ≫ snd _ _) ▷ Δ[1]) ≫
        coherentHomCylinder (EnrichedCompositionTriangle.corner P Q a).2
          (EnrichedCompositionTriangle.corner P Q b).2 := by
  rw [← Functor.map_comp, ← coherentHomCylinder_naturality,
    ← comp_whiskerRight_assoc]
  change ((k ≫ (𝟙 _ ≫ snd _ _)) ▷ Δ[1]) ≫ _ = _
  rw [Category.id_comp]
  rfl

private abbrev edgeParam₀₁ (P Q : SSet.{u}) :
    P ⊗ Q ⟶ P ⊗ (𝟙_ SSet.{u}) :=
  lift (fst P Q) (toUnit _)

private abbrev edgeParam₁₂ (P Q : SSet.{u}) :
    P ⊗ Q ⟶ (𝟙_ SSet.{u}) ⊗ Q :=
  lift (toUnit _) (snd P Q)

set_option backward.isDefEq.respectTransparency false in
private theorem liftedTriangle_edge₀₁ (P Q : SSet.{u}) :
    ((P ⊗ Q) ◁ SSet.stdSimplex.δ (2 : Fin 3)) ≫ liftedTriangle P Q =
      (edgeParam₀₁ P Q ▷ Δ[1]) ≫ coherentHomCylinder (C := E P Q) Label.first Label.middle := by
  let : Mono ((N).map (incl P Q)) :=
    nerve_mono_of_enrichedFullyFaithful_injective _ (EnrichedCompositionTriangle.incl_injective P Q)
      (fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _)))
  apply (cancel_mono ((N).map (incl P Q))).1
  apply product_hom_ext
  · simp only [Category.assoc, liftedTriangle_spec, face_productTriangle_first]
    rw [projected_edge_first (a := Label.first) (b := Label.middle) (edgeParam₀₁ P Q),
      phaseFace_id (2 : Fin 3) (1 : Fin 2) (by decide), tensorHom_id]
    change (fst P Q ▷ Δ[1]) ≫ coherentHomCylinder (C := W P) (src P) (tgt P) =
      (((lift (fst P Q) (toUnit (P ⊗ Q))) ≫ fst P (𝟙_ SSet.{u})) ▷ Δ[1]) ≫
        coherentHomCylinder (C := W P) (src P) (tgt P)
    rw [lift_fst]
  · simp only [Category.assoc, liftedTriangle_spec, face_productTriangle_second]
    rw [projected_edge_second (a := Label.first) (b := Label.middle) (edgeParam₀₁ P Q), phaseFace_zero,
      cylinder_const_time_zero (C := W Q) (src Q) (tgt Q)]
    change _ = _ ≫ coherentHomCylinder (C := W Q) (src Q) (src Q)
    rw [coherentHomCylinder_of_isTerminal _ isTerminalTensorUnit, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
private theorem liftedTriangle_edge₁₂ (P Q : SSet.{u}) :
    ((P ⊗ Q) ◁ SSet.stdSimplex.δ (0 : Fin 3)) ≫ liftedTriangle P Q =
      (edgeParam₁₂ P Q ▷ Δ[1]) ≫ coherentHomCylinder (C := E P Q) Label.middle Label.last := by
  let : Mono ((N).map (incl P Q)) :=
    nerve_mono_of_enrichedFullyFaithful_injective _ (EnrichedCompositionTriangle.incl_injective P Q)
      (fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _)))
  apply (cancel_mono ((N).map (incl P Q))).1
  apply product_hom_ext
  · simp only [Category.assoc, liftedTriangle_spec, face_productTriangle_first]
    rw [projected_edge_first (a := Label.middle) (b := Label.last) (edgeParam₁₂ P Q), phaseFace_one,
      cylinder_const_time_one (C := W P) (src P) (tgt P)]
    change _ = _ ≫ coherentHomCylinder (C := W P) (tgt P) (tgt P)
    rw [coherentHomCylinder_of_isTerminal _ isTerminalTensorUnit, SSet.comp_const]
  · simp only [Category.assoc, liftedTriangle_spec, face_productTriangle_second]
    rw [projected_edge_second (a := Label.middle) (b := Label.last) (edgeParam₁₂ P Q),
      phaseFace_id (0 : Fin 3) (0 : Fin 2) (by decide), tensorHom_id]
    change (snd P Q ▷ Δ[1]) ≫ coherentHomCylinder (C := W Q) (src Q) (tgt Q) =
      (((lift (toUnit (P ⊗ Q)) (snd P Q)) ≫ snd (𝟙_ SSet.{u}) Q) ▷ Δ[1]) ≫
        coherentHomCylinder (C := W Q) (src Q) (tgt Q)
    rw [lift_snd]

set_option backward.isDefEq.respectTransparency false in
private theorem liftedTriangle_edge₀₂ (P Q : SSet.{u}) :
    ((P ⊗ Q) ◁ SSet.stdSimplex.δ (1 : Fin 3)) ≫ liftedTriangle P Q =
      coherentHomCylinder (C := E P Q) Label.first Label.last := by
  let : Mono ((N).map (incl P Q)) :=
    nerve_mono_of_enrichedFullyFaithful_injective _ (EnrichedCompositionTriangle.incl_injective P Q)
      (fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _)))
  apply (cancel_mono ((N).map (incl P Q))).1
  simp only [Category.assoc, liftedTriangle_spec]
  have h : coherentHomCylinder (C := E P Q) Label.first Label.last =
      (𝟙 (P ⊗ Q) ▷ Δ[1]) ≫ coherentHomCylinder (C := E P Q) Label.first Label.last := by
    rw [id_whiskerRight, Category.id_comp]
  nth_rw 1 [h]
  apply product_hom_ext
  · simp only [Category.assoc, face_productTriangle_first]
    rw [projected_edge_first (P := P) (Q := Q) (a := Label.first) (b := Label.last) (𝟙 (P ⊗ Q)),
      phaseFace_id (1 : Fin 3) (1 : Fin 2) (by decide), tensorHom_id, Category.id_comp]
    rfl
  · simp only [Category.assoc, face_productTriangle_second]
    rw [projected_edge_second (P := P) (Q := Q) (a := Label.first) (b := Label.last) (𝟙 (P ⊗ Q)),
      phaseFace_id (1 : Fin 3) (0 : Fin 2) (by decide), tensorHom_id, Category.id_comp]
    rfl

section faces

variable {P Q : SSet.{u}} {C : SmallSimplicialCategory.{u}} {a b c : C}
  (f : P ⟶ (a ⟶[SSet.{u}] b)) (g : Q ⟶ (b ⟶[SSet.{u}] c))

/-- A family of coherent triangles for composition of two enriched
families with independent parameters. -/
def coherentCompositionPrism : (P ⊗ Q) ⊗ Δ[2] ⟶ (N).obj C :=
  liftedTriangle P Q ≫ (N).map (EnrichedCompositionTriangle.evaluate f g)

set_option backward.isDefEq.respectTransparency false in
/-- The first edge is the cylinder of the first enriched family. -/
theorem coherentCompositionPrism_first :
    ((P ⊗ Q) ◁ SSet.stdSimplex.δ (2 : Fin 3)) ≫ coherentCompositionPrism f g =
      ((fst P Q ≫ f) ▷ Δ[1]) ≫ coherentHomCylinder a b := by
  rw [coherentCompositionPrism, ← Category.assoc, liftedTriangle_edge₀₁, Category.assoc,
    ← coherentHomCylinder_naturalityTo _ _ _ (EnrichedCompositionTriangle.evaluate_first f g)
      (EnrichedCompositionTriangle.evaluate_middle f g),
    ← comp_whiskerRight_assoc, EnrichedCompositionTriangle.evaluate_firstHom, lift_fst_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The second edge is the cylinder of the second enriched family. -/
theorem coherentCompositionPrism_second :
    ((P ⊗ Q) ◁ SSet.stdSimplex.δ (0 : Fin 3)) ≫ coherentCompositionPrism f g =
      ((snd P Q ≫ g) ▷ Δ[1]) ≫ coherentHomCylinder b c := by
  rw [coherentCompositionPrism, ← Category.assoc, liftedTriangle_edge₁₂, Category.assoc,
    ← coherentHomCylinder_naturalityTo _ _ _ (EnrichedCompositionTriangle.evaluate_middle f g)
      (EnrichedCompositionTriangle.evaluate_last f g),
    ← comp_whiskerRight_assoc, EnrichedCompositionTriangle.evaluate_secondHom, lift_snd_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The long edge is the cylinder of the enriched composite. -/
theorem coherentCompositionPrism_long :
    ((P ⊗ Q) ◁ SSet.stdSimplex.δ (1 : Fin 3)) ≫ coherentCompositionPrism f g =
      (((f ⊗ₘ g) ≫ eComp SSet.{u} a b c) ▷ Δ[1]) ≫ coherentHomCylinder a c := by
  rw [coherentCompositionPrism, ← Category.assoc, liftedTriangle_edge₀₂,
    ← coherentHomCylinder_naturalityTo _ _ _ (EnrichedCompositionTriangle.evaluate_first f g)
      (EnrichedCompositionTriangle.evaluate_last f g),
    EnrichedCompositionTriangle.evaluate_longHom]

end faces

end

end HigherToposTheory
