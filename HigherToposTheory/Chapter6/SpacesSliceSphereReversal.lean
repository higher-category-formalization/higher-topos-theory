module

public import HigherToposTheory.Chapter6.SpacesSliceSphereComposition
import all HigherToposTheory.Chapter6.SpacesSliceSphereComposition
import all HigherToposTheory.Chapter6.SpacesSliceSphereRecognition
import all HigherToposTheory.Chapter6.SpacesSliceSphereCone
import all HigherToposTheory.Chapter4.FirstFiberWeakEquivalence
import all HigherToposTheory.Chapter4.PointedYonedaTriangles
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import all HigherToposTheory.Chapter5.AdjointColimitPreservation
import LeanFormalizations.Quasicategories.MappingSpaceDuality

/-! # Opposite cylinders of mapping families -/

open CategoryTheory Limits Opposite SSet MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.SpacesSliceMapping

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K T C : SSet.{u}} {x y : C _⦋0⦌}

private abbrev revI (n : ℕ) := (SSet.stdSimplex.opIso.{u} ⦋n⦌).inv

private def flipPrism {n : ℕ} (p : T ⊗ (Δ[n] : SSet.{u}) ⟶ C) : T.op ⊗ Δ[n] ⟶ C.op :=
  T.op ◁ revI n ≫ opFunctor.map p

private theorem flip_precomp {n : ℕ} (p : T ⊗ (Δ[n] : SSet.{u}) ⟶ C) (k : K ⟶ T) :
    (opFunctor.map k ▷ Δ[n]) ≫ flipPrism p = flipPrism ((k ▷ Δ[n]) ≫ p) := by
  rw [flipPrism, flipPrism, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  rfl

private theorem flip_zero (p : T ⊗ I ⟶ C) :
    SSet.ι₀ ≫ flipPrism p = opFunctor.map (SSet.ι₁ ≫ p) := by
  rw [flipPrism, Functor.map_comp, ← Category.assoc]
  congr 1

private theorem flip_one (p : T ⊗ I ⟶ C) :
    SSet.ι₁ ≫ flipPrism p = opFunctor.map (SSet.ι₀ ≫ p) := by
  rw [flipPrism, Functor.map_comp, ← Category.assoc]
  congr 1

private def opLeft (f : T ⟶ leftMappingSpace x y) :
    T.op ⟶ rightMappingSpace (opObjEquiv.symm y) (opObjEquiv.symm x) :=
  opFunctor.map f ≫ (leftMappingSpaceOpIso x y).hom ≫ (rightMappingSpaceIso _ _).inv

private theorem opLeft_std {n : ℕ} (f : (Δ[n] : SSet.{u}) ⟶ leftMappingSpace x y) :
    (rightMappingSpaceHomEquiv _ _ _ (revI n ≫ opLeft f)).val =
      simplicialJoinBifunctor.map (revI n ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        oppositeLimitConeDiagram (K := Δ[n]) (leftMappingSpaceHomEquiv Δ[n] x y f).val := by
  rw [← rightMappingSpaceIso_probe, opLeft, Category.assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, leftMappingSpaceHomEquiv_standard_val]
  let a := opObjEquiv.symm y
  let b := opObjEquiv.symm x
  change (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv _
    (Under.mk (SSet.const b : (Δ[0] : SSet.{u}) ⟶ C.op))).symm
    ((revI n ≫ opFunctor.map f ≫ (leftMappingSpaceOpIso x y).hom) ≫
      pullback.fst (leftJoinExtensionsProjection (SSet.const b)) (SSet.const a))).right = _
  dsimp only [a,b]
  rw [rightAdjunction_right_yoneda, Category.assoc, Category.assoc, leftMappingSpaceOpIso_hom_fst,
    ← Functor.map_comp_assoc, ← Category.assoc (revI n), SSet.yonedaEquiv_comp,
    yonedaEquiv_map_op, oppositePointUndercategoryIso_app_right, Equiv.apply_symm_apply]
  simp only [oppositeLimitConeDiagram, simplicialLeftConeOpIso, oppositeUnderJoinSimplexIso,
    Iso.trans_inv, Functor.mapIso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc]
  rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id,
    ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
  rfl

private theorem opLeft_precomp (k : K ⟶ T) (f : T ⟶ leftMappingSpace x y) :
    opLeft (k ≫ f) = opFunctor.map k ≫ opLeft f := by
  rw [opLeft, opLeft, Functor.map_comp, Category.assoc]

private theorem op_probe_ext {D : SSet.{u}} {a b : T.op ⟶ D}
    (h : ∀ n (k : (Δ[n] : SSet.{u}) ⟶ T),
      revI n ≫ opFunctor.map k ≫ a = revI n ≫ opFunctor.map k ≫ b) : a = b := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro t
  let k := SSet.yonedaEquiv.symm (opObjEquiv t)
  have e := congrArg SSet.yonedaEquiv (h n k)
  rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, revI, yonedaEquiv_map_op,
    SSet.yonedaEquiv_comp, yonedaEquiv_map_op, show SSet.yonedaEquiv k = opObjEquiv t from Equiv.apply_symm_apply _ _] at e
  exact e

private theorem opposite_precomp (k : K ⟶ T) (f : T ⟶ leftMappingSpace x y) :
    simplicialJoinBifunctor.map (opFunctor.map k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      oppositeLimitConeDiagram (K := T) (leftMappingSpaceHomEquiv T x y f).val =
      oppositeLimitConeDiagram (K := K) (leftMappingSpaceHomEquiv K x y (k ≫ f)).val := by
  rw [leftMappingSpaceHomEquiv_naturality]
  have h := simplicialJoinOpIso_naturality (𝟙 (Δ[0] : SSet.{u})) k
  rw [CategoryTheory.Functor.map_id] at h
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at h
  simp only [oppositeLimitConeDiagram, simplicialLeftConeOpIso, Iso.trans_inv,
    Functor.mapIso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc, Functor.map_comp]
  erw [reassoc_of% h]
  have H : simplicialJoinBifunctor.map (opFunctor.map k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      simplicialJoinBifunctor.map (𝟙 T.op ×ₘ revI 0) =
      simplicialJoinBifunctor.map (𝟙 K.op ×ₘ revI 0) ≫
        simplicialJoinBifunctor.map (opFunctor.map k ×ₘ 𝟙 (Δ[0] : SSet.{u}).op) := by
    rw [← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp]
    simp
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) H).trans (Category.assoc _ _ _))

private theorem opLeft_cone (f : T ⟶ leftMappingSpace x y) :
    (rightMappingSpaceHomEquiv _ _ _ (opLeft f)).val =
      oppositeLimitConeDiagram (K := T) (leftMappingSpaceHomEquiv T x y f).val := by
  let a := leftMappingSpaceHomEquiv T x y f
  let e := rightMappingSpaceHomEquiv T.op (opObjEquiv.symm y) (opObjEquiv.symm x)
  let b : {q : HigherToposTheory.simplicialJoin T.op (Δ[0] : SSet.{u}) ⟶ C.op //
      simplicialJoinInl _ _ ≫ q = SSet.const (opObjEquiv.symm y) ∧
      simplicialJoinInr _ _ ≫ q = SSet.const (opObjEquiv.symm x)} :=
    ⟨oppositeLimitConeDiagram (K := T) a.val, by
      change simplicialRightConeDiagram.app T.op ≫ (simplicialLeftConeOpIso T).inv ≫ opFunctor.map a.val = _
      erw [simplicialLeftConeOpIso_inv_diagram_assoc, ← Functor.map_comp]
      change opFunctor.map (simplicialJoinInr _ _ ≫ a.val) = _
      rw [show simplicialJoinInr Δ[0] T ≫ a.val = SSet.const y from a.property.2, op_const_eq], by
      rw [oppositeLimitConeDiagram, ← Category.assoc, oppositeApexInclusion, Category.assoc,
        ← Functor.map_comp, show simplicialJoinInl Δ[0] T ≫ a.val = SSet.const x from a.property.1, op_const_eq, SSet.comp_const]⟩
  suffices opLeft f = e.symm b by
    change (e (opLeft f)).val = b.val
    rw [this, Equiv.apply_symm_apply]
  apply op_probe_ext
  intro n k
  apply (rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [← opLeft_precomp, opLeft_std, ← opposite_precomp,
    rightMappingSpaceHomEquiv_naturality _ _ (revI n), rightMappingSpaceHomEquiv_naturality]
  change _ = _ ≫ _ ≫ (e (e.symm b)).val
  rw [Equiv.apply_symm_apply]

private theorem opLeft_prism (f : T ⟶ leftMappingSpace x y) :
    cylinderFamilyPrism (opLeft f ≫ rightMappingSpaceCylinderInclusion _ _) =
      uncurry (colimitConeNaturalTransformation
        (oppositeLimitConeDiagram (K := T) (leftMappingSpaceHomEquiv T x y f).val)) := by
  rw [← pointOvercategoryArrowPrism_rightMapping, pointOvercategoryArrowPrism_probe,
    ← simplicialOvercategoryFiberHomEquiv_val, ← rightMappingSpaceHomEquiv_val,
    opLeft_cone, colimitConeNaturalTransformation, uncurry_curry, coneEdgeShape, Category.assoc]
  congr 1

private theorem prism_ext {n : ℕ} (e : C ≅ Δ[n]) {f g : T ⊗ I ⟶ C}
    (h₀ : SSet.ι₀ ≫ f = SSet.ι₀ ≫ g) (h₁ : SSet.ι₁ ≫ f = SSet.ι₁ ≫ g) : f = g := by
  apply (cancel_mono e.hom).1
  apply standardSimplex_hom_ext_vertices
  rintro ⟨t,i⟩
  obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective i
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> decide) with rfl | rfl
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (· ≫ e.hom) h₀) (op ⦋0⦌)) t
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (· ≫ e.hom) h₁) (op ⦋0⦌)) t

private theorem flip_shape (n : ℕ) :
    (revI n ▷ I) ≫ flipPrism ((β_ (Δ[n] : SSet.{u}) I).hom ≫ cylinderToPrefixPointJoin n) =
      (β_ Δ[n] I).hom ≫ cylinderToSuffixPointJoin n ≫
        simplicialJoinBifunctor.map (revI n ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ (simplicialLeftConeOpIso Δ[n]).inv := by
  let P := (β_ (Δ[n] : SSet.{u}) I).hom ≫ cylinderToPrefixPointJoin n
  let Q := (β_ (Δ[n] : SSet.{u}) I).hom ≫ cylinderToSuffixPointJoin n
  let R := simplicialJoinBifunctor.map (revI n ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ (simplicialLeftConeOpIso Δ[n]).inv
  have p₀ : SSet.ι₀ ≫ P = stdSimplex.isTerminalObj₀.from _ ≫ simplicialJoinInl Δ[0] Δ[n] := by
    rw [show SSet.ι₀ ≫ P = leftCylinderEndpoint 0 Δ[n] ≫ cylinderToPrefixPointJoin n by
          unfold P; rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint],
      (cylinderToPrefixPointJoin_endpoints n).1]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have p₁ : SSet.ι₁ ≫ P = simplicialJoinInr Δ[0] Δ[n] := by
    unfold P; rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint]
    exact (cylinderToPrefixPointJoin_endpoints n).2
  have q₀ : SSet.ι₀ ≫ Q = simplicialJoinInl Δ[n] Δ[0] := by
    unfold Q; rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint]
    exact (cylinderToSuffixPointJoin_endpoints n).1
  have q₁ : SSet.ι₁ ≫ Q = stdSimplex.isTerminalObj₀.from _ ≫ simplicialJoinInr Δ[n] Δ[0] := by
    unfold Q; rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint, (cylinderToSuffixPointJoin_endpoints n).2]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [← Category.assoc (β_ _ _).hom]
  change _ ≫ flipPrism P = Q ≫ R
  have h₀ : SSet.ι₀ ≫ (revI n ▷ I) ≫ flipPrism P = SSet.ι₀ ≫ Q ≫ R := by
    unfold R
    rw [← Category.assoc, show SSet.ι₀ ≫ (revI n ▷ I) = revI n ≫ SSet.ι₀ by rfl,
      Category.assoc, flip_zero, p₁, ← Category.assoc _ Q, q₀, ← Category.assoc,
      simplicialJoinInl_naturality, Category.assoc]
    exact congrArg (revI n ≫ ·) (simplicialLeftConeOpIso_inv_diagram _).symm
  have h₁ : SSet.ι₁ ≫ (revI n ▷ I) ≫ flipPrism P = SSet.ι₁ ≫ Q ≫ R := by
    unfold R
    rw [← Category.assoc, show SSet.ι₁ ≫ (revI n ▷ I) = revI n ≫ SSet.ι₁ by rfl,
      Category.assoc, flip_one, p₀, Functor.map_comp, ← Category.assoc _ Q, q₁, Category.assoc,
      ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.id_comp,
      oppositeApexInclusion, ← Category.assoc, ← Category.assoc]
    apply congrArg (· ≫ _)
    exact (stdSimplex.isTerminalObj₀.ofIso (stdSimplex.opIso ⦋0⦌).symm).hom_ext _ _
  let e := opFunctor.mapIso (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 n) ≪≫
    stdSimplex.opIso _
  exact prism_ext e h₀ h₁

private theorem opLeft_flip_std {n : ℕ} (f : (Δ[n] : SSet.{u}) ⟶ leftMappingSpace x y) :
    cylinderFamilyPrism (opLeft f ≫ rightMappingSpaceCylinderInclusion _ _) =
      flipPrism (cylinderFamilyPrism (f ≫ leftMappingSpaceToCylinderFiber _ _)) := by
  apply (cancel_epi (revI n ▷ I)).1
  rw [← cylinderFamilyPrism_precomp, ← Category.assoc (revI n), cylinderFamilyPrism,
    rightMappingSpaceCylinderInclusion_computation, opLeft_std, oppositeLimitConeDiagram,
    cylinderFamilyPrism, leftMappingSpaceToCylinderFiber_computation, ← Category.assoc (β_ _ _).hom,
    ← Category.assoc (β_ _ _).hom]
  simp only [flipPrism, Functor.map_comp, Category.assoc]
  have h := flip_shape.{u} n
  simp only [flipPrism, Functor.map_comp] at h
  exact ((reassoc_of% h) _).symm

private theorem opLeft_flip (f : T ⟶ leftMappingSpace x y) :
    cylinderFamilyPrism (opLeft f ≫ rightMappingSpaceCylinderInclusion _ _) =
      flipPrism (cylinderFamilyPrism (f ≫ leftMappingSpaceToCylinderFiber _ _)) := by
  have h {K : SSet.{u}} (a b : T.op ⊗ I ⟶ K)
      (e : ∀ n (k : (Δ[n] : SSet.{u}) ⟶ T), (opFunctor.map k ▷ I) ≫ a = (opFunctor.map k ▷ I) ≫ b) :
      a = b := by
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨t,i⟩
    let k := SSet.yonedaEquiv.symm (opObjEquiv t)
    let j := SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app (e n k) (op ⦋n⦌))
      ((opObjEquiv.symm j,i) : ((Δ[n] : SSet.{u}).op ⊗ I) _⦋n⦌)
    have ht : (opFunctor.map k).app (op ⦋n⦌) (opObjEquiv.symm j) = t :=
      SSet.yonedaEquiv_symm_app_id (opObjEquiv t)
    change a.app _ ((opFunctor.map k).app _ (opObjEquiv.symm j), i) =
      b.app _ ((opFunctor.map k).app _ (opObjEquiv.symm j), i) at he
    rwa [ht] at he
  apply h
  intro n k
  rw [← cylinderFamilyPrism_precomp, ← Category.assoc, ← opLeft_precomp,
    opLeft_flip_std, flip_precomp, Category.assoc, cylinderFamilyPrism_precomp]

private abbrev dbl (T : SSet.{u}) := opFunctorCompOpFunctorIso.app T

private theorem opLeft_reverse (f : T ⟶ rightMappingSpace x y) :
    opLeft (opFunctor.map f ≫ (reversedMappingIso x y).hom) =
      (dbl T).hom ≫ f ≫ rightMappingSpaceMap (dbl C).inv x y := by
  let a := opObjEquiv.symm y
  let b := opObjEquiv.symm x
  let g : T ⟶ (leftMappingSpace a b).op :=
    f ≫ rightMappingSpaceMap (dbl C).inv x y ≫ (rightMappingSpaceIso _ _).hom ≫ (leftMappingSpaceOpIso a b).inv
  have h : opFunctor.map f ≫ (reversedMappingIso x y).hom =
      opFunctor.map g ≫ (dbl (leftMappingSpace a b)).hom := by
    simp only [g, reversedMappingIso, Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
      Iso.symm_hom, Functor.map_comp, Category.assoc, dbl, a, b]
  rw [h, opLeft, Functor.map_comp, Category.assoc]
  have e : opFunctor.map (opFunctor.map g) ≫ opFunctor.map (dbl (leftMappingSpace a b)).hom =
      (dbl T).hom ≫ g := opFunctorCompOpFunctorIso.hom.naturality g
  rw [← Category.assoc, e]
  simp only [g, Category.assoc]
  erw [Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]

private theorem flip_twice (p : T ⊗ I ⟶ C) :
    flipPrism (flipPrism p) = ((dbl T).hom ▷ I) ≫ p ≫ (dbl C).inv := by
  have hi : revI 1 ≫ opFunctor.map (revI 1) = (dbl I).inv := by
    apply (cancel_mono (dbl I).hom).1
    rw [Iso.inv_hom_id]
    apply standardSimplex_hom_ext_vertices
    intro t
    obtain ⟨i,rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i <;> rfl
  rw [flipPrism, flipPrism, Functor.map_comp, ← Category.assoc]
  have hh : T.op.op ◁ revI 1 ≫ opFunctor.map (T.op ◁ revI 1) = T.op.op ◁ (dbl I).inv := by
    rw [← hi, MonoidalCategory.whiskerLeft_comp]
    rfl
  rw [hh]
  have hp : p ≫ (dbl C).inv = (dbl (T ⊗ I)).inv ≫ opFunctor.map (opFunctor.map p) :=
    opFunctorCompOpFunctorIso.inv.naturality p
  rw [hp, ← Category.assoc]
  rfl

private theorem flip_injective {p q : T ⊗ I ⟶ C} (h : flipPrism p = flipPrism q) : p = q := by
  have e := congrArg flipPrism h
  rw [flip_twice, flip_twice, cancel_epi, cancel_mono] at e
  exact e

/-- The reverse comparison changes suffix cylinders into prefix cylinders,
reversing both the parameter simplicial set and the interval. -/
private theorem reversedMapping_cylinder (f : T ⟶ rightMappingSpace x y) :
    cylinderFamilyPrism (opFunctor.map f ≫ (reversedMappingIso x y).hom ≫
      leftMappingSpaceToCylinderFiber _ _) =
    flipPrism (cylinderFamilyPrism (f ≫ rightMappingSpaceCylinderInclusion _ _)) := by
  apply flip_injective
  have h := cylinderFamilyPrism_rightMappingMapTo f (dbl C).inv rfl rfl
  rw [eqToHom_refl, Category.id_comp] at h
  rw [← Category.assoc, ← opLeft_flip, opLeft_reverse, Category.assoc, Category.assoc,
    cylinderFamilyPrism_precomp, flip_twice]
  exact congrArg ((dbl T).hom ▷ I ≫ ·) h

private theorem prism_extensional {f g : T ⟶ cylinderMappingFiber x y}
    (h : cylinderFamilyPrism f = cylinderFamilyPrism g) : f = g := by
  apply (cylinderMappingFiberHomEquiv x y).injective
  apply Subtype.ext
  exact (cancel_epi (β_ T I).hom).1 h

private theorem flip_localize [C.Quasicategory] (f : K ⟶ rightMappingSpace x y) :
    ∃ b b' : K.op ⟶ cylinderMappingFiber (opObjEquiv.symm y) (opObjEquiv.symm x),
      cylinderFamilyPrism b = uncurry (colimitConeNaturalTransformation
        (oppositeLimitConeDiagram (K := K) (rightFamilyCone x y f))) ∧
      toKanHomotopyCategory.map b = toKanHomotopyCategory.map b' ∧
      cylinderFamilyPrism b' =
        flipPrism (cylinderFamilyPrism (f ≫ rightMappingSpaceCylinderInclusion _ _)) := by
  let i := leftMappingSpaceToCylinderFiber x y
  let r := (leftRetraction_exists x y).choose
  let g := f ≫ rightMappingSpaceCylinderInclusion _ _
  obtain ⟨w,hw⟩ := prism_exists (x := opObjEquiv.symm y) (z := opObjEquiv.symm x)
    (flipPrism (cylinderFamilyPrism (𝟙 (cylinderMappingFiber x y))))
    (by rw [flip_zero, cylinderFamilyPrism_one, op_const_eq])
    (by rw [flip_one, cylinderFamilyPrism_zero, op_const_eq])
  have hw' {B : SSet.{u}} (k : B ⟶ cylinderMappingFiber x y) :
      cylinderFamilyPrism (opFunctor.map k ≫ w) = flipPrism (cylinderFamilyPrism k) := by
    rw [cylinderFamilyPrism_precomp, hw, flip_precomp, ← cylinderFamilyPrism_precomp, Category.comp_id]
  refine ⟨opLeft (g ≫ r) ≫ rightMappingSpaceCylinderInclusion _ _,
    opFunctor.map g ≫ w, opLeft_prism _, ?_, hw' _⟩
  have he : opLeft (g ≫ r) ≫ rightMappingSpaceCylinderInclusion _ _ =
      opFunctor.map ((g ≫ r) ≫ i) ≫ w := by
    apply prism_extensional
    rw [hw', opLeft_flip]
  have hi := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences
    (opFunctor.map i) ((simplicialGeometricWeakEquivalences_opFunctor_map_iff i).2
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x y)))
  have hr : i ≫ r = 𝟙 _ := (leftRetraction_exists x y).choose_spec
  have hri : toKanHomotopyCategory.map (opFunctor.map (r ≫ i)) = 𝟙 _ := by
    apply (cancel_epi (toKanHomotopyCategory.map (opFunctor.map i))).1
    rw [← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, hr, Category.id_comp, Category.comp_id]
  rw [he, Category.assoc g r, opFunctor.map_comp g, Category.assoc, toKanHomotopyCategory.map_comp,
    toKanHomotopyCategory.map_comp, hri, Category.id_comp, toKanHomotopyCategory.map_comp]

private theorem flip_face (p : T ⊗ (Δ[2] : SSet.{u}) ⟶ C) (i : Fin 3) :
    T.op ◁ stdSimplex.δ i ≫ flipPrism p = flipPrism (T ◁ stdSimplex.δ (Fin.rev i) ≫ p) := by
  have h : stdSimplex.δ i ≫ revI.{u} 2 = revI 1 ≫ opFunctor.map (stdSimplex.δ (Fin.rev i)) := by
    fin_cases i <;> apply SSet.yonedaEquiv.injective <;> apply stdSimplex.ext <;>
      intro k <;> fin_cases k <;> rfl
  rw [flipPrism, flipPrism, Functor.map_comp, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    h, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rfl

section Composition

variable {D : SmallSimplicialCategory.{u}} {a b c : D}

private abbrev vertex (a : D) := (coherentNerveVertexEquiv D).symm a

private theorem reversed_composition
    [(simplicialNerveFunctor.obj D).Quasicategory]
    [(simplicialNerveFunctor.obj D).op.Quasicategory]
    (f : T ⟶ (a ⟶[SSet.{u}] b)) (g : K ⟶ (b ⟶[SSet.{u}] c))
    (q : HigherToposTheory.simplicialJoin K.op (Δ[0] : SSet.{u}) ⟶ (simplicialNerveFunctor.obj D).op)
    (hq : q = oppositeLimitConeDiagram (K := K)
      (rightFamilyCone _ _ (g ≫ coherentHomToRightMapping b c)))
    (hx : colimitConeDiagram q = SSet.const (opObjEquiv.symm (vertex c)))
    (ha : colimitConeApex q = opObjEquiv.symm (vertex b))
    {z : (simplicialNerveFunctor.obj D).op _⦋0⦌}
    (r : T.op ⟶ leftMappingSpace (opObjEquiv.symm (vertex b)) z)
    (d : T.op ⟶ (ihom K.op).obj (cylinderMappingFiber (opObjEquiv.symm (vertex c)) z))
    (hr : cylinderFamilyPrism (r ≫ leftMappingSpaceToCylinderFiber _ _) =
      flipPrism ((f ▷ I) ≫ coherentHomCylinder a b))
    (hd : cylinderFamilyPrism (uncurry d) = flipPrism
      (((β_ K T).hom ≫ (f ⊗ₘ g) ≫ eComp SSet.{u} a b c) ▷ I ≫ coherentHomCylinder a c)) :
    toKanHomotopyCategory.map (r ≫ eqToHom (congrArg (fun u ↦ leftMappingSpace u z) ha.symm) ≫
      constantConeMappingSpaceComposition q hx z) = toKanHomotopyCategory.map d := by
  obtain ⟨s,t,hs,h,ht⟩ := flip_localize (g ≫ coherentHomToRightMapping b c)
  rw [← hq] at hs
  rw [Category.assoc, cylinderFamilyPrism_precomp] at ht
  apply constantConeComposition_at_apex q hx ha r hs h
  let p := ((β_ K T).hom ▷ (Δ[2] : SSet.{u})) ≫ coherentCompositionPrism f g
  have hp (i : Fin 3) : (K ⊗ T) ◁ stdSimplex.δ i ≫ p =
      ((β_ K T).hom ▷ I) ≫ (T ⊗ K) ◁ stdSimplex.δ i ≫ coherentCompositionPrism f g := by
    unfold p
    rw [whisker_exchange_assoc]
  refine ⟨flipPrism p, ?_, ?_, ?_⟩
  · refine (flip_face p 2).trans ?_
    rw [hp, show Fin.rev (2 : Fin 3) = 0 by rfl, coherentCompositionPrism_second,
      ← comp_whiskerRight_assoc, ← Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
      cylinderFamilyPrism_precomp, ht]
    exact (flip_precomp ((g ▷ I) ≫ coherentHomCylinder b c) (fst K T)).trans
      (by rw [← comp_whiskerRight_assoc]) |>.symm
  · refine (flip_face p 0).trans ?_
    rw [hp, show Fin.rev (0 : Fin 3) = 2 by rfl, coherentCompositionPrism_first,
      ← comp_whiskerRight_assoc, ← Category.assoc, CartesianMonoidalCategory.braiding_hom_fst,
      cylinderFamilyPrism_precomp, hr]
    exact (flip_precomp ((f ▷ I) ≫ coherentHomCylinder a b) (snd K T)).trans
      (by rw [← comp_whiskerRight_assoc]) |>.symm
  · refine (flip_face p 1).trans ?_
    rw [hp, show Fin.rev (1 : Fin 3) = 1 by rfl, coherentCompositionPrism_long,
      ← comp_whiskerRight_assoc, hd]

end Composition

end

end HigherToposTheory.SpacesSliceMapping
