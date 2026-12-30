module

import all HigherToposTheory.Chapter6.OriginalHemisphereTargetFinalTransport
import all HigherToposTheory.Chapter6.OriginalHemisphereJointArrow

/-!
# Family-parameterized coherent arrow prism and prism-to-edge cone extraction

HTT Remark 6.5.1.5 (April 2017, printed p. 660, PDF p. 678). Generalizes
`JointArrow.arrowPrism` to allow the middle morphism `g : S ⟶ (B ⟶[SSet] C)`
to vary over an arbitrary simplicial shape `S` (in particular `S = Equator i`),
keeping the four prescribed coherent faces (`start`, `long`, `base`, `upper`)
exact on all simplices. Also defines `coneEdgeOfPrism`, converting any
`prismFaces` witness at `T = M = Δ[0]` into an explicit 1-simplex
`Δ[1] ⟶ fatOvercategory d` via the monotone map `φ : Δ[1] ⊗ Δ[1] ⟶ Δ[2]`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TargetArrow

local notation "N" => simplicialNerveFunctor

private inductive Corner : Type u where
  | aa
  | bb
  | cc
  | dd
open Corner

variable (T S : SSet.{u})
private abbrev unitObj : SSet.{u} := 𝟙_ _
private abbrev ptObj : SSet.{u} := Δ[0]
private abbrev boxCat := prodCat (W T) (prodCat (W S) (W unitObj.{u}))
private def corner : Corner.{u} → boxCat T S := fun x => match x with
  | aa => (src T, src S, src unitObj.{u})
  | bb => (tgt T, src S, src unitObj.{u})
  | cc => (tgt T, tgt S, src unitObj.{u})
  | dd => (tgt T, tgt S, tgt unitObj.{u})

@[instance_reducible] private def enrichment : EnrichedCategory SSet.{u} Corner.{u} where
  Hom x y := corner T S x ⟶[SSet] corner T S y
  id x := eId SSet (corner T S x)
  comp x y z := eComp SSet (corner T S x) (corner T S y) (corner T S z)
  id_comp x y := e_id_comp SSet (corner T S x) (corner T S y)
  comp_id x y := e_comp_id SSet (corner T S x) (corner T S y)
  assoc w x y z := e_assoc SSet (corner T S w) (corner T S x) (corner T S y) (corner T S z)

private def pathCat : SmallSimplicialCategory.{u} :=
  letI := enrichment T S
  EnrichedCat.of SSet.{u} Corner.{u}

private def incl : pathCat T S ⟶ boxCat T S where
  obj := corner T S
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    let x' := corner T S x
    let y' := corner T S y
    let z' := corner T S z
    change eComp SSet x' y' z' ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet x' y' z'
    simp only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]

private theorem injective : Function.Injective (incl T S).obj := by
  change Function.Injective (corner T S)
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

variable {T S} (f : T ⟶ (A ⟶[SSet] B)) (g : S ⟶ (B ⟶[SSet] C))
  (h : (Δ[0] : SSet.{u}) ⟶ (C ⟶[SSet] D))

private def evalMap : ∀ x y : pathCat T S, (x ⟶[SSet] y) ⟶
    (image A B C D x ⟶[SSet] image A B C D y) := fun x y => match x, y with
  | aa, aa => toUnit _ ≫ eId _ A
  | bb, bb => toUnit _ ≫ eId _ B
  | cc, cc => toUnit _ ≫ eId _ C
  | dd, dd => toUnit _ ≫ eId _ D
  | aa, bb => fst _ _ ≫ f
  | bb, cc => snd _ _ ≫ fst _ _ ≫ g
  | cc, dd => ptFrom _ ≫ h
  | aa, cc => lift (fst _ _ ≫ f) (snd _ _ ≫ fst _ _ ≫ g) ≫ eComp SSet A B C
  | bb, dd => snd _ _ ≫ fst _ _ ≫ g ≫ probePostcompose h
  | aa, dd => lift (fst _ _ ≫ f) (snd _ _ ≫ fst _ _ ≫ g) ≫ eComp SSet A B C ≫ probePostcompose h
  | bb, aa => fst _ _ ≫ emptyDesc _
  | cc, aa => fst _ _ ≫ emptyDesc _
  | dd, aa => fst _ _ ≫ emptyDesc _
  | cc, bb => snd _ _ ≫ fst _ _ ≫ emptyDesc _
  | dd, bb => snd _ _ ≫ fst _ _ ≫ emptyDesc _
  | dd, cc => snd _ _ ≫ snd _ _ ≫ emptyDesc _

private theorem assoc_app (n : SimplexCategoryᵒᵖ) (x : (A ⟶[SSet] B).obj n)
    (y : (B ⟶[SSet] C).obj n) (z : (C ⟶[SSet] D).obj n) :
    (eComp SSet A C D).app n ((eComp SSet A B C).app n (x, y), z) =
      (eComp SSet A B D).app n (x, (eComp SSet B C D).app n (y, z)) :=
  congrArg (fun k : ((A ⟶[SSet] B) ⊗ (B ⟶[SSet] C) ⊗ (C ⟶[SSet] D)) ⟶ (A ⟶[SSet] D) =>
    k.app n (x, y, z)) (e_assoc SSet A B C D)

set_option maxHeartbeats 1800000 in
private def eval : pathCat T S ⟶ V where
  obj := image A B C D
  map := evalMap f g h
  map_id x := by
    cases x <;> simp only [evalMap, image, comp_toUnit_assoc, toUnit_unit, Category.id_comp]
  map_comp x y z := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨r, s, t⟩, ⟨v, w, k⟩⟩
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
          (f.app n r) (g.app n w) (h.app n ((ptFrom (𝟙_ SSet.{u})).app n PUnit.unit))

private abbrev wc (K : SSet.{u}) := coherentHomCylinder (C := W K) (src K) (tgt K)
private abbrev sqCat (S : SSet.{u}) := prodCat (W S) (W unitObj.{u})
private abbrev projectX (T S : SSet.{u}) := pr₁ (W T) (sqCat S)
private abbrev projectY (T S : SSet.{u}) := pr₂ (W T) (sqCat S) ≫ pr₁ _ _
private abbrev projectZ (T S : SSet.{u}) := pr₂ (W T) (sqCat S) ≫ pr₂ _ _

variable {L : SSet.{u}}
private def box (k : L ⟶ T) (m : L ⟶ S) (x y z : L ⟶ Δ[1]) : L ⟶ (N).obj (boxCat T S) :=
  lift (lift k x ≫ wc T)
    (lift (lift m y ≫ wc S) (lift (toUnit _) z ≫ wc unitObj) ≫
      (coherentNerveProductIso _ _).hom) ≫ (coherentNerveProductIso _ _).hom

private theorem box_ext {k : L ⟶ T} {m : L ⟶ S} {x y z : L ⟶ Δ[1]} {r : L ⟶ (N).obj (pathCat T S)}
    (hx : r ≫ (N).map (incl T S ≫ projectX T S) = lift k x ≫ wc T)
    (hy : r ≫ (N).map (incl T S ≫ projectY T S) = lift m y ≫ wc S)
    (hz : r ≫ (N).map (incl T S ≫ projectZ T S) = lift (toUnit _) z ≫ wc unitObj) :
    r ≫ (N).map (incl T S) = box k m x y z := by
  dsimp only [projectX, projectY, projectZ] at *
  simp only [Functor.map_comp] at hx hy hz
  unfold box
  apply product_hom_ext
  · rw [Category.assoc, hx, Category.assoc, coherentNerveProductIso_π₁, lift_fst]
  · apply product_hom_ext
    · simp only [Category.assoc, coherentNerveProductIso_π₂, coherentNerveProductIso_π₁,
        lift_snd_assoc, lift_fst, hy]
    · simp only [Category.assoc, coherentNerveProductIso_π₂, lift_snd, hz]

private theorem box_pre {L' : SSet.{u}} (j : L' ⟶ L) (k : L ⟶ T) (m : L ⟶ S) (x y z : L ⟶ Δ[1]) :
    j ≫ box k m x y z = box (j ≫ k) (j ≫ m) (j ≫ x) (j ≫ y) (j ≫ z) := rfl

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

private theorem phase_const_src (P Q : SSet.{u}) (R : SSet.{u}) :
    coherentCompositionPrism (C := W R) (a := src R) (b := src R) (c := src R)
      (toUnit P) (toUnit Q) = SSet.const ((coherentNerveVertexEquiv (W R)).symm (src R)) := by
  let H := (SimplicialWalkingArrow.markedFunctorEquiv P (C := W R) (src R) (src R)).symm (toUnit P)
  have he := phase_one (Q := Q) (𝟙 P)
  apply_fun (· ≫ (N).map H.val) at he
  rw [prism_post _ _ _ H.property.1 H.property.2 H.property.2, Category.assoc,
    ← coherentHomCylinder_naturalityTo H.val _ _ H.property.1 H.property.2,
    coherentHomCylinder_of_isTerminal (C := W R) (src R) isTerminalTensorUnit,
    SSet.comp_const, SSet.comp_const] at he
  exact he

private abbrev startMap (T : SSet.{u}) :=
  lift (𝟙 T) (lift (toUnit T) (toUnit T))

private abbrev midMap (S : SSet.{u}) :=
  lift (toUnit S) (lift (𝟙 S) (toUnit S))

private abbrev compMap (T S : SSet.{u}) :=
  lift (fst T S) (lift (snd T S) (toUnit (T ⊗ S)))

private abbrev stepMap :=
  lift (toUnit ptObj.{u}) (lift (toUnit _) (toUnit _))

private abbrev upperStepMap (S : SSet.{u}) :=
  lift (toUnit S) (lift (𝟙 S) (toUnit S))

private abbrev longPrism (T S : SSet.{u}) := coherentCompositionPrism (C := pathCat T S)
  (a := aa) (b := cc) (c := dd) (compMap T S) stepMap

private abbrev upperPrism (T S : SSet.{u}) := coherentCompositionPrism (C := pathCat T S)
  (a := aa) (b := bb) (c := dd) (startMap T) (upperStepMap S)

private abbrev bottomPrism (T S : SSet.{u}) := coherentCompositionPrism (C := pathCat T S)
  (a := aa) (b := bb) (c := cc) (startMap T) (midMap S)

private abbrev basePrism (T S : SSet.{u}) := coherentCompositionPrism (C := pathCat T S)
  (a := bb) (b := cc) (c := dd) (midMap S) stepMap

private abbrev s₁ (P : SSet.{u}) := snd P (Δ[2] : SSet.{u}) ≫ stdSimplex.σ (1 : Fin 2)
private abbrev s₂ (P : SSet.{u}) := snd P (Δ[2] : SSet.{u}) ≫ stdSimplex.σ (0 : Fin 2)

private theorem long_box (T S : SSet.{u}) :
    longPrism T S ≫ (N).map (incl T S) =
      box (fst ((T ⊗ S) ⊗ ptObj) (Δ[2] : SSet.{u}) ≫ fst _ _ ≫ fst T S)
          (fst ((T ⊗ S) ⊗ ptObj) (Δ[2] : SSet.{u}) ≫ fst _ _ ≫ snd T S)
          (s₁ _) (s₁ _) (s₂ _) := by
  apply box_ext
  · rw [longPrism, prism_post _ _ _ (rfl : _ = src T) (rfl : _ = tgt T) (rfl : _ = tgt T)]
    exact phase_one (Q := ptObj) (fst T S)
  · rw [longPrism, prism_post _ _ _ (rfl : _ = src S) (rfl : _ = tgt S) (rfl : _ = tgt S)]
    exact phase_one (Q := ptObj) (snd T S)
  · rw [longPrism, prism_post _ _ _ (rfl : _ = src unitObj) (rfl : _ = src unitObj)
      (rfl : _ = tgt unitObj)]
    exact phase_two (P := T ⊗ S) (toUnit ptObj)

private theorem upper_box (T S : SSet.{u}) :
    upperPrism T S ≫ (N).map (incl T S) =
      box (fst (T ⊗ S) (Δ[2] : SSet.{u}) ≫ fst T S)
          (fst (T ⊗ S) (Δ[2] : SSet.{u}) ≫ snd T S)
          (s₁ _) (s₂ _) (s₂ _) := by
  apply box_ext
  · rw [upperPrism, prism_post _ _ _ (rfl : _ = src T) (rfl : _ = tgt T) (rfl : _ = tgt T)]
    exact phase_one (Q := S) (𝟙 T)
  · rw [upperPrism, prism_post _ _ _ (rfl : _ = src S) (rfl : _ = src S) (rfl : _ = tgt S)]
    exact phase_two (P := T) (𝟙 S)
  · rw [upperPrism, prism_post _ _ _ (rfl : _ = src unitObj) (rfl : _ = src unitObj)
      (rfl : _ = tgt unitObj)]
    exact phase_two (P := T) (toUnit S)

private abbrev ep (K : SSet.{u}) (i : Fin 2) := SSet.const (X := K) (stdSimplex.obj₀Equiv.symm i)

private theorem bottom_box (T S : SSet.{u}) :
    bottomPrism T S ≫ (N).map (incl T S) =
      box (fst (T ⊗ S) (Δ[2] : SSet.{u}) ≫ fst T S)
          (fst (T ⊗ S) (Δ[2] : SSet.{u}) ≫ snd T S)
          (s₁ _) (s₂ _) (ep _ 0) := by
  apply box_ext
  · rw [bottomPrism, prism_post _ _ _ (rfl : _ = src T) (rfl : _ = tgt T) (rfl : _ = tgt T)]
    exact phase_one (Q := S) (𝟙 T)
  · rw [bottomPrism, prism_post _ _ _ (rfl : _ = src S) (rfl : _ = src S) (rfl : _ = tgt S)]
    exact phase_two (P := T) (𝟙 S)
  · rw [bottomPrism, prism_post _ _ _ (rfl : _ = src unitObj) (rfl : _ = src unitObj)
      (rfl : _ = src unitObj)]
    change coherentCompositionPrism (C := W unitObj) (a := src unitObj) (b := src unitObj)
        (c := src unitObj) (toUnit T) (toUnit S) = _
    rw [phase_const_src]
    change SSet.const ((coherentNerveVertexEquiv (W unitObj)).symm (src unitObj)) =
      toUnit _ ≫ SSet.ι₀ ≫ wc unitObj
    rw [wc, coherentHomCylinder_zero (C := W unitObj) (src unitObj) (tgt unitObj), SSet.comp_const]

private theorem base_box (k : L ⟶ T) (j : L ⟶ (S ⊗ ptObj) ⊗ Δ[2]) :
    j ≫ basePrism T S ≫ (N).map (incl T S) =
      box k (j ≫ fst (S ⊗ ptObj) (Δ[2] : SSet.{u}) ≫ fst S ptObj)
          (ep _ 1) (j ≫ s₁ _) (j ≫ s₂ _) := by
  rw [← Category.assoc]
  apply box_ext
  · rw [Category.assoc, basePrism,
      prism_post _ _ _ (rfl : _ = tgt T) (rfl : _ = tgt T) (rfl : _ = tgt T)]
    change j ≫ coherentCompositionPrism (C := W T) (a := tgt T) (b := tgt T) (c := tgt T)
        (toUnit S) (toUnit ptObj) = k ≫ ι₁ ≫ wc T
    rw [phase_const, wc, coherentHomCylinder_one (C := W T) (src T) (tgt T),
      SSet.comp_const, SSet.comp_const]
  · rw [Category.assoc, basePrism,
      prism_post _ _ _ (rfl : _ = src S) (rfl : _ = tgt S) (rfl : _ = tgt S)]
    exact congrArg (j ≫ ·) (phase_one (Q := ptObj) (𝟙 S))
  · rw [Category.assoc, basePrism,
      prism_post _ _ _ (rfl : _ = src unitObj) (rfl : _ = src unitObj) (rfl : _ = tgt unitObj)]
    exact congrArg (j ≫ ·) (phase_two (P := S) (toUnit ptObj))

private abbrev startCylinder (T S : SSet.{u}) :=
  (startMap T ▷ Δ[1]) ≫ coherentHomCylinder (C := pathCat T S) aa bb

private abbrev arg (P : SSet.{u}) (n : ℕ) := fst (P ⊗ Δ[1]) (Δ[n] : SSet.{u}) ≫ snd _ _
private abbrev ord (P : SSet.{u}) := lift (arg P 1) (snd _ _) ≫ arrowOrdinal
private abbrev param (P : SSet.{u}) (n : ℕ) := fst (P ⊗ Δ[1]) (Δ[n] : SSet.{u}) ≫ fst _ _
private abbrev toTriangle {P : SSet.{u}} (k : L ⟶ P) (j : L ⟶ Δ[2]) := lift (k ≫ secondParam P) j

private abbrev boxPrism (T S : SSet.{u}) :=
  box (param (T ⊗ S) 2 ≫ fst T S)
      (param (T ⊗ S) 2 ≫ snd T S)
      (s₁ _) (s₂ _)
      (lift (arg (T ⊗ S) 2) (s₂ _) ≫ arrowOrdinal ≫ stdSimplex.σ (0 : Fin 2))

private theorem boxPrism_start (T S : SSet.{u}) :
    (((T ⊗ S) ⊗ Δ[1]) ◁ stdSimplex.δ (2 : Fin 3)) ≫ boxPrism T S =
      ((fst (T ⊗ S) Δ[1] ≫ fst T S) ▷ Δ[1]) ≫ startCylinder T S ≫ (N).map (incl T S) := by
  let m0 : (T ⊗ S) ⊗ Δ[1] ⟶ S := fst (T ⊗ S) Δ[1] ≫ snd T S
  have h1 : (((T ⊗ S) ⊗ Δ[1]) ◁ stdSimplex.δ (2 : Fin 3)) ≫ boxPrism T S =
      box (fst ((T ⊗ S) ⊗ Δ[1]) Δ[1] ≫ fst (T ⊗ S) Δ[1] ≫ fst T S)
          (fst ((T ⊗ S) ⊗ Δ[1]) Δ[1] ≫ m0)
          (snd _ _) (ep _ 0) (ep _ 0) := by
    rw [boxPrism, box_pre]
    congr 1
    all_goals
      apply stdSimplex_hom_ext_on_vertices
      rintro ⟨⟨⟨t, s⟩, i⟩, j⟩
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
      fin_cases i <;> fin_cases j <;> rfl
  rw [h1]
  have h2 : (((fst (T ⊗ S) Δ[1] ≫ fst T S) ▷ Δ[1]) ≫ startCylinder T S) ≫ (N).map (incl T S) =
      box (fst ((T ⊗ S) ⊗ Δ[1]) Δ[1] ≫ fst (T ⊗ S) Δ[1] ≫ fst T S)
          (fst ((T ⊗ S) ⊗ Δ[1]) Δ[1] ≫ m0)
          (snd _ _) (ep _ 0) (ep _ 0) := by
    apply box_ext
    · rw [Category.assoc,
        show startCylinder T S ≫ (N).map (incl T S ≫ projectX T S) =
          lift (fst T Δ[1]) (snd _ _) ≫ wc T by
          rw [startCylinder, Category.assoc, ← coherentHomCylinder_naturalityTo _ _ _
            (rfl : _ = src T) (rfl : _ = tgt T)]; rfl,
        ← Category.assoc]
      congr 1
    · rw [Category.assoc, startCylinder, Category.assoc,
        ← coherentHomCylinder_naturalityTo _ _ _ (rfl : _ = src S) (rfl : _ = src S),
        coherentHomCylinder_of_isTerminal (C := W S) (src S) isTerminalTensorUnit,
        SSet.comp_const, SSet.comp_const]
      change _ = (fst _ _ ≫ m0) ≫ ι₀ ≫ wc S
      rw [wc, coherentHomCylinder_zero (C := W S) (src S) (tgt S), SSet.comp_const]
      exact (SSet.comp_const _ _).symm
    · rw [Category.assoc, startCylinder, Category.assoc,
        ← coherentHomCylinder_naturalityTo _ _ _ (rfl : _ = src unitObj) (rfl : _ = src unitObj),
        coherentHomCylinder_of_isTerminal (C := W unitObj) (src unitObj) isTerminalTensorUnit,
        SSet.comp_const, SSet.comp_const]
      change _ = toUnit _ ≫ ι₀ ≫ wc unitObj
      rw [wc, coherentHomCylinder_zero (C := W unitObj) (src unitObj) (tgt unitObj), SSet.comp_const]
      exact (SSet.comp_const _ _).symm
  rw [← Category.assoc]
  exact h2.symm

private theorem boxPrism_long (T S : SSet.{u}) :
    (((T ⊗ S) ⊗ Δ[1]) ◁ stdSimplex.δ (1 : Fin 3)) ≫ boxPrism T S =
      toTriangle (param (T ⊗ S) 1) (ord (T ⊗ S)) ≫ longPrism T S ≫ (N).map (incl T S) := by
  rw [boxPrism, box_pre, long_box, box_pre]
  congr 1
  all_goals
    apply stdSimplex_hom_ext_on_vertices
    rintro ⟨⟨⟨t, s⟩, i⟩, j⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    fin_cases i <;> fin_cases j <;> rfl

private theorem boxPrism_base (T S : SSet.{u}) :
    (((T ⊗ S) ⊗ Δ[1]) ◁ stdSimplex.δ (0 : Fin 3)) ≫ boxPrism T S =
      toTriangle (param (T ⊗ S) 1 ≫ snd T S) (ord (T ⊗ S)) ≫ basePrism T S ≫ (N).map (incl T S) := by
  rw [boxPrism, box_pre, base_box (param (T ⊗ S) 1 ≫ fst T S)]
  congr 1
  all_goals
    apply stdSimplex_hom_ext_on_vertices
    rintro ⟨⟨⟨t, s⟩, i⟩, j⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    fin_cases i <;> fin_cases j <;> rfl

private theorem boxPrism_upper (T S : SSet.{u}) :
    ((ι₁ : T ⊗ S ⟶ (T ⊗ S) ⊗ Δ[1]) ▷ Δ[2]) ≫ boxPrism T S =
      upperPrism T S ≫ (N).map (incl T S) := by
  rw [boxPrism, box_pre, upper_box]
  congr 1
  · apply stdSimplex_hom_ext_on_vertices
    rintro ⟨⟨t, s⟩, j⟩
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    fin_cases j <;> rfl

private theorem boxPrism_bottom (T S : SSet.{u}) :
    ((ι₀ : T ⊗ S ⟶ (T ⊗ S) ⊗ Δ[1]) ▷ Δ[2]) ≫ boxPrism T S =
      bottomPrism T S ≫ (N).map (incl T S) := by
  rw [boxPrism, box_pre, bottom_box]
  congr 1
  · apply stdSimplex_hom_ext_on_vertices
    rintro ⟨⟨t, s⟩, j⟩
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    fin_cases j <;> rfl

private theorem boxPrism_lift (T S : SSet.{u}) :
    ∃ r : ((T ⊗ S) ⊗ Δ[1]) ⊗ Δ[2] ⟶ (N).obj (pathCat T S), r ≫ (N).map (incl T S) = boxPrism T S := by
  apply nerve_factor_of_vertices _ (injective T S) (fun _ _ => inferInstanceAs (IsIso (𝟙 _)))
  rintro ⟨k, j⟩
  have h (j : Fin 3) (l : ((T ⊗ S) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (N).obj (pathCat T S))
      (e : (((T ⊗ S) ⊗ Δ[1]) ◁ stdSimplex.δ j) ≫ boxPrism T S = l ≫ (N).map (incl T S)) (i : Fin 2) :
      coherentNerveVertexEquiv (boxCat T S) (((((T ⊗ S) ⊗ Δ[1]) ◁ stdSimplex.δ j) ≫ boxPrism T S).app _
        (k, stdSimplex.obj₀Equiv.symm i)) ∈ Set.range (incl T S).obj := by
    rw [e]
    exact ⟨_, (coherentNerveVertexEquiv_naturality (incl T S)
      (l.app _ (k, stdSimplex.obj₀Equiv.symm i))).symm⟩
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
  fin_cases j
  · exact h 2 _ (by rw [boxPrism_start, ← Category.assoc]) 0
  · exact h 2 _ (by rw [boxPrism_start, ← Category.assoc]) 1
  · exact h 0 _ (by rw [boxPrism_base, ← Category.assoc]) 1

/-- The family-parameterized coherent arrow prism for `f : T ⟶ (A ⟶ B)`,
`g : S ⟶ (B ⟶ C)`, and `h : Δ[0] ⟶ (C ⟶ D)`. -/
def familyArrowPrism := (boxPrism_lift T S).choose ≫ (N).map (eval f g h)

private theorem arrow_face {L : SSet.{u}} {j : L ⟶ ((T ⊗ S) ⊗ Δ[1]) ⊗ Δ[2]}
    {R : SSet.{u}} {k : L ⟶ R} {m : R ⟶ (N).obj (pathCat T S)}
    (e : j ≫ boxPrism T S = k ≫ m ≫ (N).map (incl T S)) :
    j ≫ familyArrowPrism f g h = k ≫ m ≫ (N).map (eval f g h) := by
  have : Mono ((N).map (incl T S)) := nerve_mono_of_enrichedFullyFaithful_injective _
    (injective T S) (fun _ _ => inferInstanceAs (IsIso (𝟙 _)))
  have E : j ≫ (boxPrism_lift T S).choose = k ≫ m := by
    apply (cancel_mono ((N).map (incl T S))).mp
    rw [Category.assoc, Category.assoc, (boxPrism_lift T S).choose_spec, e]
  rw [familyArrowPrism, ← Category.assoc, E, Category.assoc]

theorem familyArrow_start :
    (((T ⊗ S) ⊗ Δ[1]) ◁ stdSimplex.δ (2 : Fin 3)) ≫ familyArrowPrism f g h =
      ((fst (T ⊗ S) Δ[1] ≫ fst T S ≫ f) ▷ Δ[1]) ≫ coherentHomCylinder A B := by
  rw [arrow_face _ _ _ (boxPrism_start T S), startCylinder, Category.assoc,
    ← coherentHomCylinder_naturalityTo _ _ _ (rfl : _ = A) (rfl : _ = B),
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  rfl

private theorem stepMap_point {K : SSet.{u}} (l : ptObj ⟶ K) :
    stepMap ≫ ptFrom _ ≫ l = l := by
  rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (stepMap ≫ _) (𝟙 ptObj), Category.id_comp]

theorem familyArrow_long :
    (((T ⊗ S) ⊗ Δ[1]) ◁ stdSimplex.δ (1 : Fin 3)) ≫ familyArrowPrism f g h =
      toTriangle (param (T ⊗ S) 1) (ord (T ⊗ S)) ≫
        coherentCompositionPrism ((f ⊗ₘ g) ≫ eComp SSet A B C) h := by
  rw [arrow_face _ _ _ (boxPrism_long T S), longPrism,
    prism_post _ _ _ (rfl : _ = A) (rfl : _ = C) (rfl : _ = D)]
  congr 2
  exact stepMap_point h

theorem familyArrow_base :
    (((T ⊗ S) ⊗ Δ[1]) ◁ stdSimplex.δ (0 : Fin 3)) ≫ familyArrowPrism f g h =
      toTriangle (param (T ⊗ S) 1 ≫ snd T S) (ord (T ⊗ S)) ≫
        coherentCompositionPrism g h := by
  rw [arrow_face _ _ _ (boxPrism_base T S), basePrism,
    prism_post _ _ _ (rfl : _ = B) (rfl : _ = C) (rfl : _ = D)]
  congr 2
  exact stepMap_point h

theorem familyArrow_upper :
    ((ι₁ : T ⊗ S ⟶ (T ⊗ S) ⊗ Δ[1]) ▷ Δ[2]) ≫ familyArrowPrism f g h =
      coherentCompositionPrism f (g ≫ probePostcompose h) := by
  rw [arrow_face _ _ _ ((boxPrism_upper T S).trans (Category.id_comp _).symm),
    Category.id_comp, upperPrism,
    prism_post _ _ _ (rfl : _ = A) (rfl : _ = B) (rfl : _ = D)]
  rfl

theorem familyArrow_bottom :
    ((ι₀ : T ⊗ S ⟶ (T ⊗ S) ⊗ Δ[1]) ▷ Δ[2]) ≫ familyArrowPrism f g h =
      coherentCompositionPrism f g := by
  rw [arrow_face _ _ _ ((boxPrism_bottom T S).trans (Category.id_comp _).symm),
    Category.id_comp, bottomPrism,
    prism_post _ _ _ (rfl : _ = A) (rfl : _ = B) (rfl : _ = C)]
  rfl

end TargetArrow

section ConeEdgeOfPrism

private abbrev cePt := (Δ[0] : SSet.{u})
private abbrev ceEdge := (Δ[1] : SSet.{u})

/-- Monotone map `Δ[1] ⊗ Δ[1] ⟶ Δ[2]` sending `(0, 0) ↦ 0`, `(1, 0) ↦ 1`,
`(0, 1) ↦ 2`, `(1, 1) ↦ 2`. -/
def edgeTriangleMap : ceEdge.{u} ⊗ ceEdge.{u} ⟶ (Δ[2] : SSet.{u}) :=
  { app n := ↾fun pq ↦
      stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.mk ⟨fun j =>
          if (stdSimplex.objEquiv pq.2).toOrderHom j = 1 then 2
          else if (stdSimplex.objEquiv pq.1).toOrderHom j = 1 then 1
          else 0, by
          intro a b hab
          have h1 := (stdSimplex.objEquiv pq.1).toOrderHom.monotone hab
          have h2 := (stdSimplex.objEquiv pq.2).toOrderHom.monotone hab
          dsimp only
          by_cases h2a : (stdSimplex.objEquiv pq.2).toOrderHom a = 1
          · have h2b : (stdSimplex.objEquiv pq.2).toOrderHom b = 1 :=
              le_antisymm (Fin.le_last _) (le_trans (le_of_eq h2a.symm) h2)
            simp [h2a, h2b]
          · by_cases h2b : (stdSimplex.objEquiv pq.2).toOrderHom b = 1
            · by_cases h1a : (stdSimplex.objEquiv pq.1).toOrderHom a = 1 <;>
                simp [h2a, h2b, h1a]
            · by_cases h1a : (stdSimplex.objEquiv pq.1).toOrderHom a = 1
              · have h1b : (stdSimplex.objEquiv pq.1).toOrderHom b = 1 :=
                  le_antisymm (Fin.le_last _) (le_trans (le_of_eq h1a.symm) h1)
                simp [h2a, h2b, h1a, h1b]
              · by_cases h1b : (stdSimplex.objEquiv pq.1).toOrderHom b = 1 <;>
                  simp [h2a, h2b, h1a, h1b]⟩)
    naturality {n m} φ := by
      apply ConcreteCategory.hom_ext
      rintro ⟨p, q⟩
      apply stdSimplex.objEquiv.injective
      ext j
      rfl }

private theorem edgeTriangleMap_t0 :
    SSet.ι₀ ≫ edgeTriangleMap.{u} = stdSimplex.δ (2 : Fin 3) := by
  apply stdSimplex_hom_ext_on_vertices
  intro x
  obtain ⟨x, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases x <;> rfl

private theorem edgeTriangleMap_t1 :
    SSet.ι₁ ≫ edgeTriangleMap.{u} =
      stdSimplex.isTerminalObj₀.from ceEdge ≫ stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
  apply stdSimplex_hom_ext_on_vertices
  intro x
  obtain ⟨x, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases x <;> rfl

private theorem edgeTriangleMap_s0 :
    (stdSimplex.δ (1 : Fin 2) ▷ ceEdge) ≫ edgeTriangleMap.{u} =
      snd cePt ceEdge ≫ stdSimplex.δ (1 : Fin 3) := by
  apply stdSimplex_hom_ext_on_vertices
  rintro ⟨x, y⟩
  obtain ⟨x, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  obtain ⟨y, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  fin_cases x; fin_cases y <;> rfl

private theorem edgeTriangleMap_s1 :
    (stdSimplex.δ (0 : Fin 2) ▷ ceEdge) ≫ edgeTriangleMap.{u} =
      snd cePt ceEdge ≫ stdSimplex.δ (0 : Fin 3) := by
  apply stdSimplex_hom_ext_on_vertices
  rintro ⟨x, y⟩
  obtain ⟨x, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  obtain ⟨y, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  fin_cases x; fin_cases y <;> rfl

/-- Extract an explicit fat cone 1-simplex `fatJoin Δ[1] K ⟶ D` directly from
a `prismFaces` witness at `T = M = Δ[0]`. Its `δ 1` end is `r`, its `δ 0` end
is `b`, its apex edge `fatJoinInl` is the `fatJoinCylinder` edge of `l`, and
its base `fatJoinInr` is `fatJoinInr _ _ ≫ b`. -/
def coneEdgeOfPrism {K D : SSet.{u}}
    (l : fatJoin cePt cePt ⟶ D) (b r : fatJoin cePt K ⟶ D)
    (P : (cePt ⊗ (cePt ⊗ K)) ⊗ (Δ[2] : SSet.{u}) ⟶ D)
    (hP : prismFaces l b r P) :
    fatJoin ceEdge K ⟶ D := by
  let σ : (ceEdge ⊗ K) ⊗ ceEdge ⟶ (cePt ⊗ (cePt ⊗ K)) ⊗ (Δ[2] : SSet.{u}) :=
    lift (lift (stdSimplex.isTerminalObj₀.from _)
        (lift (stdSimplex.isTerminalObj₀.from _) (fst (ceEdge ⊗ K) ceEdge ≫ snd ceEdge K)))
      (lift (fst (ceEdge ⊗ K) ceEdge ≫ fst ceEdge K) (snd (ceEdge ⊗ K) ceEdge) ≫ edgeTriangleMap)
  let edgeApex : ceEdge ⟶ D :=
    lift (lift (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _)) (𝟙 ceEdge) ≫
      fatJoinCylinder cePt cePt ≫ l
  refine fatJoin.desc edgeApex (σ ≫ P) (fatJoinInr cePt K ≫ b) ?_ ?_
  · have hσ₀ : (SSet.ι₀ : ceEdge ⊗ K ⟶ (ceEdge ⊗ K) ⊗ ceEdge) ≫ σ =
        lift (lift (stdSimplex.isTerminalObj₀.from _)
          (lift (stdSimplex.isTerminalObj₀.from _) (snd ceEdge K))) (fst ceEdge K) ≫
          ((cePt ⊗ (cePt ⊗ K)) ◁ stdSimplex.δ (2 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · apply CartesianMonoidalCategory.hom_ext
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · simp [σ]
      · dsimp only [σ]
        rw [Category.assoc, lift_snd, ← Category.assoc,
          show SSet.ι₀ ≫ lift (fst (ceEdge ⊗ K) ceEdge ≫ fst ceEdge K) (snd (ceEdge ⊗ K) ceEdge) =
            fst ceEdge K ≫ SSet.ι₀ by
              apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const],
          Category.assoc, edgeTriangleMap_t0]
        simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc]
    rw [← Category.assoc, hσ₀, Category.assoc, hP.1]
    dsimp only [edgeApex]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ fatJoinCylinder cePt cePt ≫ l) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  · have hσ₁ : (SSet.ι₁ : ceEdge ⊗ K ⟶ (ceEdge ⊗ K) ⊗ ceEdge) ≫ σ =
        lift (lift (stdSimplex.isTerminalObj₀.from _)
          (lift (stdSimplex.isTerminalObj₀.from _) (snd ceEdge K)))
          (stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2)) ≫
          ((cePt ⊗ (cePt ⊗ K)) ◁ stdSimplex.δ (0 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · apply CartesianMonoidalCategory.hom_ext
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · simp [σ]
      · dsimp only [σ]
        rw [Category.assoc, lift_snd, ← Category.assoc,
          show SSet.ι₁ ≫ lift (fst (ceEdge ⊗ K) ceEdge ≫ fst ceEdge K) (snd (ceEdge ⊗ K) ceEdge) =
            fst ceEdge K ≫ SSet.ι₁ by
              apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const],
          Category.assoc, edgeTriangleMap_t1, ← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (fst ceEdge K ≫ _) (stdSimplex.isTerminalObj₀.from _)]
        simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc]
    rw [← Category.assoc, hσ₁, Category.assoc, hP.2.2, ← Category.assoc, ← Category.assoc]
    have hι : (lift (lift (stdSimplex.isTerminalObj₀.from _)
        (lift (stdSimplex.isTerminalObj₀.from _) (snd ceEdge K)))
        (stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2)) ≫
        (snd cePt (cePt ⊗ K) ▷ ceEdge)) =
        lift (stdSimplex.isTerminalObj₀.from _) (snd ceEdge K) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp
      · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [hι, Category.assoc, Category.assoc, ι₁_fatJoinCylinder_assoc, lift_snd_assoc]

theorem coneEdgeOfPrism_base {K D : SSet.{u}}
    (l : fatJoin cePt cePt ⟶ D) (b r : fatJoin cePt K ⟶ D)
    (P : (cePt ⊗ (cePt ⊗ K)) ⊗ (Δ[2] : SSet.{u}) ⟶ D)
    (hP : prismFaces l b r P) :
    fatJoinInr ceEdge K ≫ coneEdgeOfPrism l b r P hP = fatJoinInr cePt K ≫ b :=
  fatJoin.inr_desc _ _ _ _ _

theorem coneEdgeOfPrism_apex {K D : SSet.{u}}
    (l : fatJoin cePt cePt ⟶ D) (b r : fatJoin cePt K ⟶ D)
    (P : (cePt ⊗ (cePt ⊗ K)) ⊗ (Δ[2] : SSet.{u}) ⟶ D)
    (hP : prismFaces l b r P) :
    fatJoinInl ceEdge K ≫ coneEdgeOfPrism l b r P hP =
      lift (lift (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _)) (𝟙 ceEdge) ≫
        fatJoinCylinder cePt cePt ≫ l :=
  fatJoin.inl_desc _ _ _ _ _

theorem coneEdgeOfPrism_start {K D : SSet.{u}}
    (l : fatJoin cePt cePt ⟶ D) (b r : fatJoin cePt K ⟶ D)
    (P : (cePt ⊗ (cePt ⊗ K)) ⊗ (Δ[2] : SSet.{u}) ⟶ D)
    (hP : prismFaces l b r P)
    (hl₀ : fatJoinInl cePt cePt ≫ l = fatJoinInl cePt K ≫ r)
    (hbr : fatJoinInr cePt K ≫ b = fatJoinInr cePt K ≫ r) :
    fatJoin.map (stdSimplex.δ (1 : Fin 2)) (𝟙 K) ≫ coneEdgeOfPrism l b r P hP = r := by
  apply fatJoin.hom_ext
  · rw [fatJoin.inl_map_assoc, coneEdgeOfPrism_apex, ← Category.assoc, ← Category.assoc]
    have h0 : stdSimplex.δ (1 : Fin 2) ≫
        lift (lift (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _)) (𝟙 ceEdge) =
        lift (𝟙 cePt) (𝟙 cePt) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [h0, Category.assoc, Category.assoc, ι₀_fatJoinCylinder_assoc, lift_fst_assoc, Category.id_comp, hl₀]
  · rw [fatJoin.cylinder_map_assoc, coneEdgeOfPrism, fatJoin.cylinder_desc, ← Category.assoc]
    have h1 : ((stdSimplex.δ (1 : Fin 2) ⊗ₘ 𝟙 K) ▷ ceEdge) ≫
        lift (lift (stdSimplex.isTerminalObj₀.from _)
            (lift (stdSimplex.isTerminalObj₀.from _) (fst (ceEdge ⊗ K) ceEdge ≫ snd ceEdge K)))
          (lift (fst (ceEdge ⊗ K) ceEdge ≫ fst ceEdge K) (snd (ceEdge ⊗ K) ceEdge) ≫
            edgeTriangleMap) =
        lift (lift (stdSimplex.isTerminalObj₀.from _)
            (lift (stdSimplex.isTerminalObj₀.from _) (fst (cePt ⊗ K) ceEdge ≫ snd cePt K)))
          (snd (cePt ⊗ K) ceEdge) ≫
          ((cePt ⊗ (cePt ⊗ K)) ◁ stdSimplex.δ (1 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · apply CartesianMonoidalCategory.hom_ext
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · simp
      · rw [Category.assoc, lift_snd, ← Category.assoc,
          show ((stdSimplex.δ (1 : Fin 2) ⊗ₘ 𝟙 K) ▷ ceEdge) ≫
              lift (fst (ceEdge ⊗ K) ceEdge ≫ fst ceEdge K) (snd (ceEdge ⊗ K) ceEdge) =
            lift (stdSimplex.isTerminalObj₀.from _) (snd (cePt ⊗ K) ceEdge) ≫
              (stdSimplex.δ (1 : Fin 2) ▷ ceEdge) by
            apply CartesianMonoidalCategory.hom_ext
            · simp only [Category.assoc, lift_fst, whiskerRight_fst_assoc, whiskerRight_fst,
                tensorHom_fst]
              rw [← Category.assoc, ← Category.assoc]
              exact congrArg (· ≫ stdSimplex.δ (1 : Fin 2))
                (stdSimplex.isTerminalObj₀.hom_ext _ _)
            · simp,
          Category.assoc, edgeTriangleMap_s0]
        simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc]
    rw [h1, Category.assoc, hP.2.1, ← Category.assoc]
    conv_rhs => rw [← Category.id_comp (fatJoinCylinder _ _), Category.assoc]
    refine congrArg (· ≫ fatJoinCylinder cePt K ≫ r) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    · simp
  · rw [fatJoin.inr_map_assoc, Category.id_comp, coneEdgeOfPrism_base, hbr]

theorem coneEdgeOfPrism_end {K D : SSet.{u}}
    (l : fatJoin cePt cePt ⟶ D) (b r : fatJoin cePt K ⟶ D)
    (P : (cePt ⊗ (cePt ⊗ K)) ⊗ (Δ[2] : SSet.{u}) ⟶ D)
    (hP : prismFaces l b r P)
    (hl₁ : fatJoinInr cePt cePt ≫ l = fatJoinInl cePt K ≫ b) :
    fatJoin.map (stdSimplex.δ (0 : Fin 2)) (𝟙 K) ≫ coneEdgeOfPrism l b r P hP = b := by
  apply fatJoin.hom_ext
  · rw [fatJoin.inl_map_assoc, coneEdgeOfPrism_apex, ← Category.assoc, ← Category.assoc]
    have h0 : stdSimplex.δ (0 : Fin 2) ≫
        lift (lift (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _)) (𝟙 ceEdge) =
        lift (𝟙 cePt) (𝟙 cePt) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [h0, Category.assoc, Category.assoc, ι₁_fatJoinCylinder_assoc, lift_snd_assoc, Category.id_comp, hl₁]
  · rw [fatJoin.cylinder_map_assoc, coneEdgeOfPrism, fatJoin.cylinder_desc, ← Category.assoc]
    have h1 : ((stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 K) ▷ ceEdge) ≫
        lift (lift (stdSimplex.isTerminalObj₀.from _)
            (lift (stdSimplex.isTerminalObj₀.from _) (fst (ceEdge ⊗ K) ceEdge ≫ snd ceEdge K)))
          (lift (fst (ceEdge ⊗ K) ceEdge ≫ fst ceEdge K) (snd (ceEdge ⊗ K) ceEdge) ≫
            edgeTriangleMap) =
        lift (lift (stdSimplex.isTerminalObj₀.from _)
            (lift (stdSimplex.isTerminalObj₀.from _) (fst (cePt ⊗ K) ceEdge ≫ snd cePt K)))
          (snd (cePt ⊗ K) ceEdge) ≫
          ((cePt ⊗ (cePt ⊗ K)) ◁ stdSimplex.δ (0 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · apply CartesianMonoidalCategory.hom_ext
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · simp
      · rw [Category.assoc, lift_snd, ← Category.assoc,
          show ((stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 K) ▷ ceEdge) ≫
              lift (fst (ceEdge ⊗ K) ceEdge ≫ fst ceEdge K) (snd (ceEdge ⊗ K) ceEdge) =
            lift (stdSimplex.isTerminalObj₀.from _) (snd (cePt ⊗ K) ceEdge) ≫
              (stdSimplex.δ (0 : Fin 2) ▷ ceEdge) by
            apply CartesianMonoidalCategory.hom_ext
            · simp only [Category.assoc, lift_fst, whiskerRight_fst_assoc, whiskerRight_fst,
                tensorHom_fst]
              rw [← Category.assoc, ← Category.assoc]
              exact congrArg (· ≫ stdSimplex.δ (0 : Fin 2))
                (stdSimplex.isTerminalObj₀.hom_ext _ _)
            · simp,
          Category.assoc, edgeTriangleMap_s1]
        simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc]
    rw [h1, Category.assoc, hP.2.2, ← Category.assoc]
    conv_rhs => rw [← Category.id_comp (fatJoinCylinder _ _), Category.assoc]
    refine congrArg (· ≫ fatJoinCylinder cePt K ≫ b) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    · simp
  · rw [fatJoin.inr_map_assoc, Category.id_comp, coneEdgeOfPrism_base]

theorem coneEdgeOfPrism_restrict {K K' D : SSet.{u}} (j : K' ⟶ K)
    (l : fatJoin cePt cePt ⟶ D) (b r : fatJoin cePt K ⟶ D)
    (P : (cePt ⊗ (cePt ⊗ K)) ⊗ (Δ[2] : SSet.{u}) ⟶ D)
    (hP : prismFaces l b r P)
    (hP' : prismFaces l (fatJoin.map (𝟙 cePt) j ≫ b) (fatJoin.map (𝟙 cePt) j ≫ r)
      (prismAlong cePt cePt j 2 ≫ P)) :
    fatJoin.map (𝟙 ceEdge) j ≫ coneEdgeOfPrism l b r P hP =
      coneEdgeOfPrism l (fatJoin.map (𝟙 cePt) j ≫ b) (fatJoin.map (𝟙 cePt) j ≫ r)
        (prismAlong cePt cePt j 2 ≫ P) hP' := by
  apply fatJoin.hom_ext
  · rw [fatJoin.inl_map_assoc, Category.id_comp, coneEdgeOfPrism_apex, coneEdgeOfPrism_apex]
  · rw [fatJoin.cylinder_map_assoc, coneEdgeOfPrism, fatJoin.cylinder_desc,
      coneEdgeOfPrism, fatJoin.cylinder_desc, ← Category.assoc, ← Category.assoc]
    congr 1
  · rw [fatJoin.inr_map_assoc, coneEdgeOfPrism_base, coneEdgeOfPrism_base, fatJoin.inr_map_assoc]

end ConeEdgeOfPrism

end

end HigherToposTheory.RelativeHomotopyBoundary
