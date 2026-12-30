module

import all HigherToposTheory.Chapter6.OriginalHemisphereJointPrism

/-!
# The three prescribed coherent triangles for the joint arrow prism

HTT Remark 6.5.1.5, p. 660. Restrict the *whole* composition triangle
at the last vertex, and compare with the two chosen arrow extensions.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Parameters
open EnrichedCompositionTriangle
open EnrichedCompositionTriangle.Label (middle last)
open RightMappingComparison (homMap)
local notation "N" => simplicialNerveFunctor
variable {P Q R : SSet.{u}} {V U : SmallSimplicialCategory.{u}}

private theorem triangle_ext {F G : obj P Q ⟶ V}
    (h : ∀ x, F.obj x = G.obj x)
    (hf : homMap F (h Label.first) (h middle) = G.map Label.first middle)
    (hg : homMap F (h middle) (h last) = G.map middle last) : F = G := by
  apply EnrichedFunctor.ext SSet h
  intro x y
  change homMap F (h x) (h y) = G.map x y
  have hi (x : obj P Q) {z : V} (e : F.obj x = z) :
      eId SSet x ≫ homMap F e e = eId SSet z := by
    subst z
    simp [homMap, F.map_id]
  have he (x : obj P Q) : homMap F (h x) (h x) = G.map x x := by
    have : Epi (eId SSet x) := by
      cases x <;> exact ⟨fun f g e => by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨⟩,⟨⟩⟩
        exact ConcreteCategory.congr_hom (congr_app e d) PUnit.unit⟩
    apply (cancel_epi (eId SSet x)).mp
    rw [hi x (h x), G.map_id]
  have hc {a b c : V} (u : F.obj Label.first = a) (v : F.obj middle = b) (w : F.obj last = c) :
      eComp SSet (C := obj P Q) Label.first middle last ≫ homMap F u w =
        (homMap F u v ⊗ₘ homMap F v w) ≫ eComp SSet a b c := by
    subst a b c
    simp [homMap, F.map_comp]
  cases x <;> cases y
  all_goals try exact hf
  all_goals try exact hg
  all_goals try exact he _
  · have H := hc (h Label.first) (h middle) (h last)
    rw [hf, hg, ← G.map_comp] at H
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a,b⟩
    have Z := ConcreteCategory.congr_hom (congr_app H d)
    exact Z ((a,PUnit.unit),(PUnit.unit,b))
  all_goals
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a,b⟩
    solve
    | exact (show False from a.property).elim
    | exact (show False from b.property).elim

private theorem triangle_post (F : obj P Q ⟶ V) {a b c : V}
    (u : F.obj Label.first = a) (v : F.obj middle = b) (w : F.obj last = c)
    (f : P ⟶ (a ⟶[SSet] b)) (g : Q ⟶ (b ⟶[SSet] c))
    (hf : homMap F u v = fst P (𝟙_ SSet) ≫ f)
    (hg : homMap F v w = snd (𝟙_ SSet) Q ≫ g) :
    liftedTriangle P Q ≫ (N).map F = coherentCompositionPrism f g := by
  have h : ∀ x, F.obj x = (evaluate f g).obj x := by
    intro x; cases x
    · exact u.trans (evaluate_first f g).symm
    · exact v.trans (evaluate_middle f g).symm
    · exact w.trans (evaluate_last f g).symm
  have H : F = evaluate f g := by
    apply triangle_ext h
    · apply (cancel_mono (eqToHom (congrArg₂ (fun x y : V => x ⟶[SSet] y)
        (evaluate_first f g) (evaluate_middle f g)))).mp
      change _ = homMap (evaluate f g) (evaluate_first f g) (evaluate_middle f g)
      rw [evaluate_firstHom, ← hf, homMap, Category.assoc, eqToHom_trans]
      rfl
    · apply (cancel_mono (eqToHom (congrArg₂ (fun x y : V => x ⟶[SSet] y)
        (evaluate_middle f g) (evaluate_last f g)))).mp
      change _ = homMap (evaluate f g) (evaluate_middle f g) (evaluate_last f g)
      rw [evaluate_secondHom, ← hg, homMap, Category.assoc, eqToHom_trans]
      rfl
  rw [H, coherentCompositionPrism]

private theorem jointHomMap_comp {E : SmallSimplicialCategory.{u}} (G : E ⟶ V) (F : V ⟶ U)
    {a b : E} {x y : V} (u : G.obj a = x) (v : G.obj b = y) :
    homMap (G ≫ F) (congrArg F.obj u) (congrArg F.obj v) =
      homMap G u v ≫ homMap F (rfl : F.obj x = _) (rfl : F.obj y = _) := by
  subst x y
  simp only [homMap, eqToHom_refl, Category.comp_id]
  rfl

private theorem prism_post {a b c : V} (f : P ⟶ (a ⟶[SSet] b)) (g : Q ⟶ (b ⟶[SSet] c))
    (F : V ⟶ U) {x y z : U} (u : F.obj a = x) (v : F.obj b = y) (w : F.obj c = z) :
    coherentCompositionPrism f g ≫ (N).map F =
      coherentCompositionPrism (f ≫ homMap F u v) (g ≫ homMap F v w) := by
  subst x y z
  rw [coherentCompositionPrism, Category.assoc, ← Functor.map_comp]
  apply triangle_post _ (congrArg F.obj (evaluate_first f g))
    (congrArg F.obj (evaluate_middle f g)) (congrArg F.obj (evaluate_last f g))
  · rw [← Category.assoc, ← evaluate_firstHom]
    exact jointHomMap_comp _ F (evaluate_first f g) (evaluate_middle f g)
  · rw [← Category.assoc, ← evaluate_secondHom]
    exact jointHomMap_comp _ F (evaluate_middle f g) (evaluate_last f g)

private theorem phase_one (k : P ⟶ R) :
    coherentCompositionPrism (C := W R) (a := src R) (b := tgt R) (c := tgt R)
      k (toUnit Q) =
    ((fst P Q ≫ k) ⊗ₘ stdSimplex.σ (1 : Fin 2)) ≫ coherentHomCylinder (C := W R) (src R) (tgt R) := by
  let H := (SimplicialWalkingArrow.markedFunctorEquiv P (C := W R) (src R) (tgt R)).symm k
  have h : homMap H.val H.property.1 H.property.2 = k :=
    (SimplicialWalkingArrow.markedFunctorEquiv P (C := W R) (src R) (tgt R)).apply_symm_apply k
  rw [← h, ← Category.comp_id (stdSimplex.σ (1 : Fin 2)),
    ← tensorHom_comp_tensorHom (fst P Q) (stdSimplex.σ (1 : Fin 2)) _ (𝟙 _)]
  rw [tensorHom_id, Category.assoc, coherentHomCylinder_naturalityTo,
    ← Category.assoc, ← productTriangle_first, ← liftedTriangle_spec,
    Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  symm
  apply triangle_post _ H.property.1 H.property.2 H.property.2
  · unfold homMap
    change (fst P (𝟙_ SSet) ≫ H.val.map (src P) (tgt P)) ≫ _ = _
    rw [Category.assoc]
  · exact isTerminalTensorUnit.hom_ext _ _

private theorem phase_two (k : Q ⟶ R) :
    coherentCompositionPrism (C := W R) (a := src R) (b := src R) (c := tgt R)
      (toUnit P) k =
    ((snd P Q ≫ k) ⊗ₘ stdSimplex.σ (0 : Fin 2)) ≫ coherentHomCylinder (C := W R) (src R) (tgt R) := by
  let H := (SimplicialWalkingArrow.markedFunctorEquiv Q (C := W R) (src R) (tgt R)).symm k
  have h : homMap H.val H.property.1 H.property.2 = k :=
    (SimplicialWalkingArrow.markedFunctorEquiv Q (C := W R) (src R) (tgt R)).apply_symm_apply k
  rw [← h, ← Category.comp_id (stdSimplex.σ (0 : Fin 2)),
    ← tensorHom_comp_tensorHom (snd P Q) (stdSimplex.σ (0 : Fin 2)) _ (𝟙 _)]
  rw [tensorHom_id, Category.assoc, coherentHomCylinder_naturalityTo,
    ← Category.assoc, ← productTriangle_second, ← liftedTriangle_spec,
    Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  symm
  apply triangle_post _ H.property.1 H.property.1 H.property.2
  · exact isTerminalTensorUnit.hom_ext _ _
  · unfold homMap
    change (snd (𝟙_ SSet) Q ≫ H.val.map (src Q) (tgt Q)) ≫ _ = _
    rw [Category.assoc]

variable {S : SSet.{u}}
private abbrev e₁ (R S : SSet.{u}) := incl R S ≫ pr₁ (W R) (W S)
private abbrev e₂ (R S : SSet.{u}) := incl R S ≫ pr₂ (W R) (W S)
private abbrev reparam (i : P ⟶ R) (j : Q ⟶ S) :=
  coherentCompositionPrism (C := obj R S) (a := Label.first) (b := middle) (c := last)
    (lift i (toUnit _)) (lift (toUnit _) j)

private theorem reparam_eq (i : P ⟶ R) (j : Q ⟶ S) :
    reparam i j = ((i ⊗ₘ j) ▷ Δ[2]) ≫ liftedTriangle R S := by
  let : Mono ((N).map (incl R S)) :=
    nerve_mono_of_enrichedFullyFaithful_injective _ (incl_injective R S)
      (fun _ _ => inferInstanceAs (IsIso (𝟙 _)))
  apply (cancel_mono ((N).map (incl R S))).mp
  apply product_hom_ext
  · rw [Category.assoc, Category.assoc, Category.assoc, liftedTriangle_spec_assoc, productTriangle_first,
      ← Functor.map_comp, reparam,
      prism_post (V := obj R S) (a := Label.first) (b := middle) (c := last) _ _ (e₁ R S)
        (rfl : _ = src R)
        (rfl : _ = tgt R) (rfl : _ = tgt R)]
    change coherentCompositionPrism (C := W R) (a := src R) (b := tgt R) (c := tgt R)
      i (toUnit Q) = _
    rw [phase_one, ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
      tensorHom_fst, Category.id_comp]
  · rw [Category.assoc, Category.assoc, Category.assoc, liftedTriangle_spec_assoc, productTriangle_second,
      ← Functor.map_comp, reparam,
      prism_post (V := obj R S) (a := Label.first) (b := middle) (c := last) _ _ (e₂ R S)
        (rfl : _ = src S)
        (rfl : _ = src S) (rfl : _ = tgt S)]
    change coherentCompositionPrism (C := W S) (a := src S) (b := src S) (c := tgt S)
      (toUnit P) j = _
    rw [phase_two, ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
      tensorHom_snd, Category.id_comp]

/-- Changing the two parameters preserves the entire coherent composition triangle. -/
theorem jointCompositionPrism_natural {a b c : V} (f : R ⟶ (a ⟶[SSet] b)) (g : S ⟶ (b ⟶[SSet] c))
    (i : P ⟶ R) (j : Q ⟶ S) :
    ((i ⊗ₘ j) ▷ Δ[2]) ≫ coherentCompositionPrism f g =
      coherentCompositionPrism (i ≫ f) (j ≫ g) := by
  rw [coherentCompositionPrism, ← Category.assoc, ← reparam_eq, reparam,
    prism_post _ _ _ (evaluate_first f g) (evaluate_middle f g) (evaluate_last f g),
    evaluate_firstHom, evaluate_secondHom]
  rfl

end Parameters

section Faces

open BifibrantSliceMappingComparison BifibrantSliceNerve KanSliceBaseChange SplitUniverseQuillen
open scoped SimplicialUnstraightening

variable {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
  (A : KanSlice Z) (i : ℕ) {D : SSet.{u+1}} (J : nerve Z ⟶ D)

private abbrev firstLeg := SSet.const (X := Δ[0])
  (coherentNerveEdgeEquiv _ _ (strictSliceNerveEdge (universalLast p q i)))

private abbrev nextLeg := SSet.const (X := Δ[0])
  (coherentNerveEdgeEquiv _ _ (strictSliceNerveEdge (boundaryChartMap p q)))

private theorem lastStart :
    universalLastFamily p q i = fst _ _ ≫ firstLeg p q i := by
  rw [firstLeg, ← universalLastFamily_point]
  rw [← Category.assoc, show fst (Δ[0] : SSet.{u+1}) Δ[0] ≫ lift (𝟙 _) (𝟙 _) = 𝟙 _ by
    apply CartesianMonoidalCategory.hom_ext <;> exact stdSimplex.isTerminalObj₀.hom_ext _ _,
    Category.id_comp]

private theorem sphereStart_last :
    ((Δ[0] : SSet.{u+1}) ◁ sphereLast i) ≫ jointSphereStart p q i =
      fst _ _ ≫ firstLeg p q i ≫ probePostcompose (V := C Z)
        (A := universalSource p q i) (B := preBoundaryObj p q) (C := midBoundaryObj q) (nextLeg p q) := by
  have h : lowerPoint.{u+1} i ≫ lowerSphere i = sphereLast i := by
    rw [lowerPoint, Category.assoc, equatorLastVertex_lowerSphere]
  rw [jointSphereStart, ← h, whiskerLeft_comp, Category.assoc, whisker_exchange_assoc,
    whisker_exchange_assoc, jointCompatibility, ← Category.assoc (L.obj _ ◁ _),
    strictLowerEnriched_lastVertex, ← Category.assoc, ← Category.assoc, ← lastStart]
  rfl

/-- The sphere prism at the common vertex is the prescribed composition
triangle with the strict composite as second leg. -/
theorem jointSpherePrism_last :
    let T := largeHom A (universalSource p q i)
    let M := (Δ[0] : SSet.{u+1})
    ((T ◁ (M ◁ sphereLast i)) ▷ Δ[2]) ≫ jointSpherePrism p q A i J =
      (fst T (M ⊗ M) ▷ Δ[2]) ≫ compositionPrism (V := C Z)
        (A := A) (B := universalSource p q i) (C := midBoundaryObj q) J
        (firstLeg p q i ≫ probePostcompose (V := C Z)
        (A := universalSource p q i) (B := preBoundaryObj p q) (C := midBoundaryObj q) (nextLeg p q)) := by
  intro T M
  rw [jointSpherePrism, ← Category.assoc, ← id_tensorHom, jointCompositionPrism_natural,
    Category.id_comp, sphereStart_last, compositionPrism, ← comp_whiskerRight_assoc]
  have e : fst T (M ⊗ M) ≫ secondParam T = (𝟙 T ⊗ₘ fst M M) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [secondParam]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [e, ← Category.assoc (_ ▷ Δ[2]), jointCompositionPrism_natural, Category.id_comp]

end Faces

end

end HigherToposTheory.RelativeHomotopyBoundary
