module

import all HigherToposTheory.Chapter4.EnrichedCompositionTriangle
import all HigherToposTheory.Chapter6.OriginalHemisphereJointFaces

/-!
# A coherent arrow prism for the joint comparison

HTT Remark 6.5.1.5, p. 660. Use four ordered corners of a product of
walking arrows. The three times are the first and second changes of
vertex of a triangle, and the second change gated by the arrow parameter.
The projection formulas determine the *whole* coherent prisms on all
four prescribed faces, before applying the chart.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JointArrow

local notation "N" => simplicialNerveFunctor

private inductive Corner : Type u where
  | aa
  | bb
  | cc
  | dd
open Corner

variable (T : SSet.{u})
private abbrev boxCat := prodCat (W T) (prodCat (W (𝟙_ SSet.{u})) (W (𝟙_ SSet.{u})))
private def corner : Corner.{u} → boxCat T := fun x => match x with
  | aa => (src T, src (𝟙_ SSet.{u}), src (𝟙_ SSet.{u}))
  | bb => (tgt T, src (𝟙_ SSet.{u}), src (𝟙_ SSet.{u}))
  | cc => (tgt T, tgt (𝟙_ SSet.{u}), src (𝟙_ SSet.{u}))
  | dd => (tgt T, tgt (𝟙_ SSet.{u}), tgt (𝟙_ SSet.{u}))

@[instance_reducible] private def enrichment : EnrichedCategory SSet.{u} Corner.{u} where
  Hom x y := corner T x ⟶[SSet] corner T y
  id x := eId SSet (corner T x)
  comp x y z := eComp SSet (corner T x) (corner T y) (corner T z)
  id_comp x y := e_id_comp SSet (corner T x) (corner T y)
  comp_id x y := e_comp_id SSet (corner T x) (corner T y)
  assoc w x y z := e_assoc SSet (corner T w) (corner T x) (corner T y) (corner T z)

private def pathCat : SmallSimplicialCategory.{u} :=
  letI := enrichment T
  EnrichedCat.of SSet.{u} Corner.{u}

private def incl : pathCat T ⟶ boxCat T where
  obj := corner T
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    let x' := corner T x
    let y' := corner T y
    let z' := corner T z
    change eComp SSet x' y' z' ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet x' y' z'
    simp only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]

private theorem injective : Function.Injective (incl T).obj := by
  change Function.Injective (corner T)
  intro x y e
  cases x <;> cases y <;> first | rfl | cases e

open EnrichedCompositionTriangle (empty emptyDesc id_comp_app comp_id_app)
variable {V : SmallSimplicialCategory.{u}} {A B C D : V}

private def image (A B C D : V) : Corner.{u} → V := fun x => match x with
  | aa => A
  | bb => B
  | cc => C
  | dd => D

private abbrev ptFrom (K : SSet.{u}) := stdSimplex.isTerminalObj₀.from K

variable {T} (f : T ⟶ (A ⟶[SSet] B)) (g : (Δ[0] : SSet.{u}) ⟶ (B ⟶[SSet] C)) (h : (Δ[0] : SSet.{u}) ⟶ (C ⟶[SSet] D))

private def evalMap : ∀ x y : pathCat T, (x ⟶[SSet] y) ⟶
    (image A B C D x ⟶[SSet] image A B C D y) := fun x y => match x, y with
  | aa, aa => toUnit _ ≫ eId _ A
  | bb, bb => toUnit _ ≫ eId _ B
  | cc, cc => toUnit _ ≫ eId _ C
  | dd, dd => toUnit _ ≫ eId _ D
  | aa, bb => fst _ _ ≫ f
  | bb, cc => ptFrom _ ≫ g
  | cc, dd => ptFrom _ ≫ h
  | aa, cc => fst _ _ ≫ f ≫ probePostcompose g
  | bb, dd => ptFrom _ ≫ g ≫ probePostcompose h
  | aa, dd => fst _ _ ≫ f ≫ probePostcompose g ≫ probePostcompose h
  | bb, aa => fst _ _ ≫ emptyDesc _
  | cc, aa => fst _ _ ≫ emptyDesc _
  | dd, aa => fst _ _ ≫ emptyDesc _
  | cc, bb => snd _ _ ≫ fst _ _ ≫ emptyDesc _
  | dd, bb => snd _ _ ≫ fst _ _ ≫ emptyDesc _
  | dd, cc => snd _ _ ≫ snd _ _ ≫ emptyDesc _

private theorem assoc_app (n : SimplexCategoryᵒᵖ) (x : (A ⟶[SSet] B).obj n)
    (y : (B ⟶[SSet] C).obj n) (z : (C ⟶[SSet] D).obj n) :
    (eComp SSet A C D).app n ((eComp SSet A B C).app n (x,y), z) =
      (eComp SSet A B D).app n (x, (eComp SSet B C D).app n (y,z)) :=
  congrArg (fun k : ((A ⟶[SSet] B) ⊗ (B ⟶[SSet] C) ⊗ (C ⟶[SSet] D)) ⟶ (A ⟶[SSet] D) =>
    k.app n (x,y,z)) (e_assoc SSet A B C D)

set_option maxHeartbeats 1800000 in
private def eval : pathCat T ⟶ V where
  obj := image A B C D
  map := evalMap f g h
  map_id x := by
    cases x <;> simp only [evalMap, image, comp_toUnit_assoc, toUnit_unit, Category.id_comp]
  map_comp x y z := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨r,s,t⟩,⟨v,w,k⟩⟩
    cases x <;> cases y <;> cases z
    all_goals first
      | rfl
      | exact (show False from (r : empty.obj n).property).elim
      | exact (show False from (s : empty.obj n).property).elim
      | exact (show False from (t : empty.obj n).property).elim
      | exact (show False from (v : empty.obj n).property).elim
      | exact (show False from (w : empty.obj n).property).elim
      | exact (show False from (k : empty.obj n).property).elim
      | exact (id_comp_app (C := V) _ _ n _).symm
      | exact (comp_id_app (C := V) _ _ n _).symm
      | exact assoc_app (V := V) (A := A) (B := B) (C := C) (D := D) n
          (f.app n r) (g.app n ((ptFrom (𝟙_ SSet.{u})).app n PUnit.unit)) (h.app n ((ptFrom (𝟙_ SSet.{u})).app n PUnit.unit))

private abbrev unitObj : SSet.{u} := 𝟙_ _
private abbrev ptObj : SSet.{u} := Δ[0]
private abbrev wc (K : SSet.{u}) := coherentHomCylinder (C := W K) (src K) (tgt K)
private abbrev sqCat := prodCat (W unitObj.{u}) (W unitObj.{u})
private abbrev projectX (T : SSet.{u}) := pr₁ (W T) sqCat
private abbrev projectY (T : SSet.{u}) := pr₂ (W T) sqCat ≫ pr₁ _ _
private abbrev projectZ (T : SSet.{u}) := pr₂ (W T) sqCat ≫ pr₂ _ _

variable {L : SSet.{u}}
private def box (k : L ⟶ T) (x y z : L ⟶ Δ[1]) : L ⟶ (N).obj (boxCat T) :=
  lift (lift k x ≫ wc T)
    (lift (lift (toUnit _) y ≫ wc unitObj) (lift (toUnit _) z ≫ wc unitObj) ≫
      (coherentNerveProductIso _ _).hom) ≫ (coherentNerveProductIso _ _).hom

private theorem box_ext {k : L ⟶ T} {x y z : L ⟶ Δ[1]} {r : L ⟶ (N).obj (pathCat T)}
    (hx : r ≫ (N).map (incl T ≫ projectX T) = lift k x ≫ wc T)
    (hy : r ≫ (N).map (incl T ≫ projectY T) = lift (toUnit _) y ≫ wc unitObj)
    (hz : r ≫ (N).map (incl T ≫ projectZ T) = lift (toUnit _) z ≫ wc unitObj) :
    r ≫ (N).map (incl T) = box k x y z := by
  dsimp only [projectX, projectY, projectZ] at *
  simp only [Functor.map_comp] at hx hy hz
  unfold box
  apply product_hom_ext
  · rw [Category.assoc, hx, Category.assoc, coherentNerveProductIso_π₁, lift_fst]
  · apply product_hom_ext
    · simp only [Category.assoc, coherentNerveProductIso_π₂, coherentNerveProductIso_π₁, lift_snd_assoc, lift_fst, hy]
    · simp only [Category.assoc, coherentNerveProductIso_π₂, lift_snd, hz]

private theorem box_pre {L' : SSet.{u}} (j : L' ⟶ L) (k : L ⟶ T) (x y z : L ⟶ Δ[1]) :
    j ≫ box k x y z = box (j ≫ k) (j ≫ x) (j ≫ y) (j ≫ z) := rfl

private theorem phase_const (P Q : SSet.{u}) (R : SSet.{u}) :
    coherentCompositionPrism (C := W R) (a := tgt R) (b := tgt R) (c := tgt R)
      (toUnit P) (toUnit Q) = SSet.const ((coherentNerveVertexEquiv (W R)).symm (tgt R)) := by
  let H := (SimplicialWalkingArrow.markedFunctorEquiv P (C := W R) (tgt R) (tgt R)).symm (toUnit P)
  have he := phase_one (Q := Q) (𝟙 P)
  apply_fun (· ≫ (N).map H.val) at he
  rw [prism_post _ _ _ H.property.1 H.property.2 H.property.2, Category.assoc,
    ← coherentHomCylinder_naturalityTo H.val _ _ H.property.1 H.property.2,
    coherentHomCylinder_of_isTerminal (C := W R) (tgt R) isTerminalTensorUnit,
    SSet.comp_const, SSet.comp_const] at he
  exact he

private abbrev startMap (T : SSet.{u}) := lift (𝟙 T) (lift (toUnit T) (toUnit T))
private abbrev stepMap := lift (toUnit ptObj.{u}) (lift (toUnit _) (toUnit _))

private abbrev longPrism (T : SSet.{u}) := coherentCompositionPrism (C := pathCat T)
  (a := aa) (b := cc) (c := dd) (startMap T) stepMap
private abbrev upperPrism (T : SSet.{u}) := coherentCompositionPrism (C := pathCat T)
  (a := aa) (b := bb) (c := dd) (startMap T) stepMap
private abbrev basePrism (T : SSet.{u}) := coherentCompositionPrism (C := pathCat T)
  (a := bb) (b := cc) (c := dd) stepMap stepMap

private abbrev s₁ (P : SSet.{u}) := snd P (Δ[2] : SSet.{u}) ≫ stdSimplex.σ (1 : Fin 2)
private abbrev s₂ (P : SSet.{u}) := snd P (Δ[2] : SSet.{u}) ≫ stdSimplex.σ (0 : Fin 2)
private abbrev prm (T : SSet.{u}) := fst (T ⊗ ptObj) (Δ[2] : SSet.{u}) ≫ fst _ _

private theorem long_box (T : SSet.{u}) :
    longPrism T ≫ (N).map (incl T) = box (prm T) (s₁ _) (s₁ _) (s₂ _) := by
  apply box_ext
  · rw [longPrism, prism_post _ _ _ (rfl : _ = src T) (rfl : _ = tgt T) (rfl : _ = tgt T)]
    exact phase_one (Q := ptObj) (𝟙 T)
  · rw [longPrism, prism_post _ _ _ (rfl : _ = src unitObj) (rfl : _ = tgt unitObj) (rfl : _ = tgt unitObj)]
    exact phase_one (Q := ptObj) (toUnit T)
  · rw [longPrism, prism_post _ _ _ (rfl : _ = src unitObj) (rfl : _ = src unitObj) (rfl : _ = tgt unitObj)]
    exact phase_two (P := T) (toUnit ptObj)

private theorem upper_box (T : SSet.{u}) :
    upperPrism T ≫ (N).map (incl T) = box (prm T) (s₁ _) (s₂ _) (s₂ _) := by
  apply box_ext
  · rw [upperPrism, prism_post _ _ _ (rfl : _ = src T) (rfl : _ = tgt T) (rfl : _ = tgt T)]
    exact phase_one (Q := ptObj) (𝟙 T)
  all_goals
    rw [upperPrism, prism_post _ _ _ (rfl : _ = src unitObj) (rfl : _ = src unitObj) (rfl : _ = tgt unitObj)]
    exact phase_two (P := T) (toUnit ptObj)

private abbrev ep (K : SSet.{u}) (i : Fin 2) := SSet.const (X := K) (stdSimplex.obj₀Equiv.symm i)

private theorem base_box (k : L ⟶ T) (j : L ⟶ (ptObj ⊗ ptObj) ⊗ Δ[2]) :
    j ≫ basePrism T ≫ (N).map (incl T) = box k (ep _ 1) (j ≫ s₁ _) (j ≫ s₂ _) := by
  rw [← Category.assoc]
  apply box_ext
  · rw [Category.assoc, basePrism, prism_post _ _ _ (rfl : _ = tgt T) (rfl : _ = tgt T) (rfl : _ = tgt T)]
    change j ≫ coherentCompositionPrism (C := W T) (a := tgt T) (b := tgt T) (c := tgt T)
        (toUnit ptObj) (toUnit ptObj) = k ≫ ι₁ ≫ wc T
    rw [phase_const, wc, coherentHomCylinder_one (C := W T) (src T) (tgt T), SSet.comp_const, SSet.comp_const]
  · rw [Category.assoc, basePrism, prism_post _ _ _ (rfl : _ = src unitObj) (rfl : _ = tgt unitObj) (rfl : _ = tgt unitObj)]
    exact congrArg (j ≫ ·) (phase_one (Q := ptObj) (toUnit ptObj))
  · rw [Category.assoc, basePrism, prism_post _ _ _ (rfl : _ = src unitObj) (rfl : _ = src unitObj) (rfl : _ = tgt unitObj)]
    exact congrArg (j ≫ ·) (phase_two (P := ptObj) (toUnit ptObj))

private abbrev startCylinder (T : SSet.{u}) :=
  (startMap T ▷ Δ[1]) ≫ coherentHomCylinder (C := pathCat T) aa bb

private theorem start_box (T : SSet.{u}) :
    startCylinder T ≫ (N).map (incl T) = box (fst T Δ[1]) (snd _ _) (ep _ 0) (ep _ 0) := by
  apply box_ext
  · rw [startCylinder, Category.assoc, ← coherentHomCylinder_naturalityTo _ _ _
      (rfl : _ = src T) (rfl : _ = tgt T)]
    rfl
  all_goals
    rw [startCylinder, Category.assoc, ← coherentHomCylinder_naturalityTo _ _ _
      (rfl : _ = src unitObj) (rfl : _ = src unitObj),
      coherentHomCylinder_of_isTerminal (C := W unitObj) (src unitObj) isTerminalTensorUnit,
      SSet.comp_const, SSet.comp_const]
    change _ = toUnit (T ⊗ Δ[1]) ≫ ι₀ ≫ wc unitObj
    rw [wc, coherentHomCylinder_zero (C := W unitObj) (src unitObj) (tgt unitObj), SSet.comp_const]

private abbrev arg (T : SSet.{u}) (n : ℕ) := fst (T ⊗ Δ[1]) (Δ[n] : SSet.{u}) ≫ snd _ _
private abbrev ord (T : SSet.{u}) := lift (arg T 1) (snd _ _) ≫ arrowOrdinal
private abbrev param (T : SSet.{u}) (n : ℕ) := fst (T ⊗ Δ[1]) (Δ[n] : SSet.{u}) ≫ fst _ _
private abbrev toTriangle (k : L ⟶ T) (j : L ⟶ Δ[2]) := lift (k ≫ secondParam T) j
private abbrev boxPrism (T : SSet.{u}) := box (param T 2) (s₁ _) (s₂ _)
  (lift (arg T 2) (s₂ _) ≫ arrowOrdinal ≫ stdSimplex.σ (0 : Fin 2))

private theorem boxPrism_start (T : SSet.{u}) :
    ((T ⊗ Δ[1]) ◁ stdSimplex.δ (2 : Fin 3)) ≫ boxPrism T =
      (fst T Δ[1] ▷ Δ[1]) ≫ startCylinder T ≫ (N).map (incl T) := by
  rw [boxPrism, box_pre, start_box, box_pre]
  congr 1
  all_goals
    apply stdSimplex_hom_ext_on_vertices
    rintro ⟨⟨t,i⟩,j⟩
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    obtain ⟨j,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    fin_cases i <;> fin_cases j <;> rfl

private theorem boxPrism_long (T : SSet.{u}) :
    ((T ⊗ Δ[1]) ◁ stdSimplex.δ (1 : Fin 3)) ≫ boxPrism T =
      toTriangle (param T 1) (ord T) ≫ longPrism T ≫ (N).map (incl T) := by
  rw [boxPrism, box_pre, long_box, box_pre]
  congr 1
  all_goals
    apply stdSimplex_hom_ext_on_vertices
    rintro ⟨⟨t,i⟩,j⟩
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    obtain ⟨j,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    fin_cases i <;> fin_cases j <;> rfl

private theorem boxPrism_base (T : SSet.{u}) :
    ((T ⊗ Δ[1]) ◁ stdSimplex.δ (0 : Fin 3)) ≫ boxPrism T =
      toTriangle (ptFrom _) (ord T) ≫ basePrism T ≫ (N).map (incl T) := by
  rw [boxPrism, box_pre, base_box (param T 1)]
  congr 1
  all_goals
    apply stdSimplex_hom_ext_on_vertices
    rintro ⟨⟨t,i⟩,j⟩
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    obtain ⟨j,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    fin_cases i <;> fin_cases j <;> rfl

private theorem boxPrism_upper (T : SSet.{u}) :
    ((ι₁ : T ⟶ T ⊗ Δ[1]) ▷ Δ[2]) ≫ boxPrism T =
      (secondParam T ▷ Δ[2]) ≫ upperPrism T ≫ (N).map (incl T) := by
  rw [boxPrism, box_pre, upper_box, box_pre]
  congr 1
  · apply stdSimplex_hom_ext_on_vertices
    rintro ⟨t,j⟩
    obtain ⟨j,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    fin_cases j <;> rfl

private theorem boxPrism_lift (T : SSet.{u}) :
    ∃ r : (T ⊗ Δ[1]) ⊗ Δ[2] ⟶ (N).obj (pathCat T), r ≫ (N).map (incl T) = boxPrism T := by
  apply nerve_factor_of_vertices _ (injective T) (fun _ _ => inferInstanceAs (IsIso (𝟙 _)))
  rintro ⟨k,j⟩
  have h (j : Fin 3) (l : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ (N).obj (pathCat T))
      (e : ((T ⊗ Δ[1]) ◁ stdSimplex.δ j) ≫ boxPrism T = l ≫ (N).map (incl T)) (i : Fin 2) :
      coherentNerveVertexEquiv (boxCat T) ((((T ⊗ Δ[1]) ◁ stdSimplex.δ j) ≫ boxPrism T).app _
        (k, stdSimplex.obj₀Equiv.symm i)) ∈ Set.range (incl T).obj := by
    rw [e]
    exact ⟨_, (coherentNerveVertexEquiv_naturality (incl T) (l.app _ (k, stdSimplex.obj₀Equiv.symm i))).symm⟩
  obtain ⟨j,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
  fin_cases j
  · exact h 2 _ (by rw [boxPrism_start, ← Category.assoc]) 0
  · exact h 2 _ (by rw [boxPrism_start, ← Category.assoc]) 1
  · exact h 0 _ (by rw [boxPrism_base, ← Category.assoc]) 1

private abbrev arrowPrism := (boxPrism_lift T).choose ≫ (N).map (eval f g h)

private theorem arrow_face {L : SSet.{u}} {j : L ⟶ (T ⊗ Δ[1]) ⊗ Δ[2]}
    {R : SSet.{u}} {k : L ⟶ R} {m : R ⟶ (N).obj (pathCat T)}
    (e : j ≫ boxPrism T = k ≫ m ≫ (N).map (incl T)) :
    j ≫ arrowPrism f g h = k ≫ m ≫ (N).map (eval f g h) := by
  have : Mono ((N).map (incl T)) := nerve_mono_of_enrichedFullyFaithful_injective _
    (injective T) (fun _ _ => inferInstanceAs (IsIso (𝟙 _)))
  have E : j ≫ (boxPrism_lift T).choose = k ≫ m := by
    apply (cancel_mono ((N).map (incl T))).mp
    rw [Category.assoc, Category.assoc, (boxPrism_lift T).choose_spec, e]
  rw [arrowPrism, ← Category.assoc, E, Category.assoc]

private theorem arrow_start :
    ((T ⊗ Δ[1]) ◁ stdSimplex.δ (2 : Fin 3)) ≫ arrowPrism f g h =
      ((fst T Δ[1] ≫ f) ▷ Δ[1]) ≫ coherentHomCylinder A B := by
  rw [arrow_face _ _ _ (boxPrism_start T), startCylinder, Category.assoc,
    ← coherentHomCylinder_naturalityTo _ _ _ (rfl : _ = A) (rfl : _ = B)]
  rfl

private theorem stepMap_point {K : SSet.{u}} (l : ptObj ⟶ K) :
    stepMap ≫ ptFrom _ ≫ l = l := by
  rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (stepMap ≫ _) (𝟙 ptObj), Category.id_comp]

private theorem arrow_long :
    ((T ⊗ Δ[1]) ◁ stdSimplex.δ (1 : Fin 3)) ≫ arrowPrism f g h =
      toTriangle (param T 1) (ord T) ≫ coherentCompositionPrism (f ≫ probePostcompose g) h := by
  rw [arrow_face _ _ _ (boxPrism_long T), longPrism,
    prism_post _ _ _ (rfl : _ = A) (rfl : _ = C) (rfl : _ = D)]
  congr 2
  exact stepMap_point h

private theorem arrow_base :
    ((T ⊗ Δ[1]) ◁ stdSimplex.δ (0 : Fin 3)) ≫ arrowPrism f g h =
      toTriangle (ptFrom _) (ord T) ≫ coherentCompositionPrism g h := by
  rw [arrow_face _ _ _ (boxPrism_base T), basePrism,
    prism_post _ _ _ (rfl : _ = B) (rfl : _ = C) (rfl : _ = D)]
  congr 2
  · exact stepMap_point g
  · exact stepMap_point h

private theorem arrow_upper :
    ((ι₁ : T ⟶ T ⊗ Δ[1]) ▷ Δ[2]) ≫ arrowPrism f g h =
      (secondParam T ▷ Δ[2]) ≫ coherentCompositionPrism f (g ≫ probePostcompose h) := by
  rw [arrow_face _ _ _ (boxPrism_upper T), upperPrism,
    prism_post _ _ _ (rfl : _ = A) (rfl : _ = B) (rfl : _ = D)]
  congr 2
  exact stepMap_point (g ≫ probePostcompose h)

end JointArrow

end

end HigherToposTheory.RelativeHomotopyBoundary
