module

public import HigherToposTheory.Chapter6.SpacesSliceSphereRecognition
public import HigherToposTheory.Chapter4.PointedYonedaTriangles
import all HigherToposTheory.Chapter4.PointedYonedaTriangles
import HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies
import HigherToposTheory.Chapter2.LeftMappingSpaces
import all HigherToposTheory.Chapter4.ConstantConeMappingSpace
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion

/-!
# Comparing the actual cone composition to a family of triangles

The fat-join witness restricts to a square. Its top edge is constant. Split
that square along its diagonal and use uniqueness of fixed-source transport
on each triangle. This keeps the entire parameter, including sphere and probe.
-/

open CategoryTheory Limits Opposite SSet MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.SpacesSliceMapping

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev I := (Δ[1] : SSet.{u})
private abbrev v (i : Fin 2) : I.{u} _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm i

private theorem face (i : Fin 3) (j : Fin 2) :
    (SSet.stdSimplex.δ i ≫ SSet.stdSimplex.σ j : I.{u} ⟶ I) =
      if (i,j) = (2,0) then SSet.const (v 0) else
      if (i,j) = (0,1) then SSet.const (v 1) else 𝟙 _ := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro t
  apply SSet.stdSimplex.ext
  intro k
  have h (l : Fin 2) :
      (SimplexCategory.σ j).toOrderHom ((SimplexCategory.δ i).toOrderHom l) =
        if (i,j) = (2,0) then 0 else if (i,j) = (0,1) then 1 else l := by
    fin_cases i <;> fin_cases j <;> fin_cases l <;> rfl
  specialize h (t k)
  split_ifs at h ⊢ <;> exact h

variable {B C : SSet.{u}} {x a z : C _⦋0⦌}

private theorem prism_exists (g : B ⊗ I ⟶ C) (h₀ : SSet.ι₀ ≫ g = SSet.const x)
    (h₁ : SSet.ι₁ ≫ g = SSet.const z) :
    ∃ f : B ⟶ cylinderMappingFiber x z, cylinderFamilyPrism f = g := by
  let e := cylinderMappingFiberHomEquiv (T := B) x z
  let t : { f : I ⊗ B ⟶ C // leftCylinderEndpoint 0 B ≫ f = SSet.const x ∧
      leftCylinderEndpoint 1 B ≫ f = SSet.const z } :=
    ⟨(β_ I B).hom ≫ g, by
      rw [← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc, SymmetricCategory.symmetry_assoc, h₀], by
      rw [← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc, SymmetricCategory.symmetry_assoc, h₁]⟩
  refine ⟨e.symm t, ?_⟩
  change (β_ B I).hom ≫ (e (e.symm t)).val = g
  rw [Equiv.apply_symm_apply]
  exact SymmetricCategory.symmetry_assoc _ _ _

private abbrev side (i j : I.{u} ⟶ I) := lift i j
private abbrev pt (i : Fin 2) : I.{u} ⟶ I := SSet.const (v i)

private theorem square_comparison [C.Quasicategory]
    (W : B ⊗ (I ⊗ I) ⟶ C) {b b' : B ⟶ cylinderMappingFiber x a}
    {r : B ⟶ cylinderMappingFiber a z} {l d : B ⟶ cylinderMappingFiber x z}
    (hb : B ◁ side (𝟙 I) (pt 0) ≫ W = cylinderFamilyPrism b)
    (hr : B ◁ side (pt 1) (𝟙 I) ≫ W = cylinderFamilyPrism r)
    (hl : B ◁ side (pt 0) (𝟙 I) ≫ W = cylinderFamilyPrism l)
    (ht : B ◁ side (𝟙 I) (pt 1) ≫ W = SSet.const z)
    (h : SSet.Homotopy b b') (F : CylinderFamilyTriangle b' r d) :
    toKanHomotopyCategory.map l = toKanHomotopyCategory.map d := by
  let diag := B ◁ side (𝟙 I) (𝟙 I) ≫ W
  have h₀ : SSet.ι₀ ≫ diag = SSet.const x := by
    have e : SSet.ι₀ ≫ B ◁ side (𝟙 I) (𝟙 I) = SSet.ι₀ ≫ B ◁ side (𝟙 I) (pt 0) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp [side, pt, v]
    unfold diag
    rw [← Category.assoc, e, Category.assoc, hb, cylinderFamilyPrism_zero]
  have h₁ : SSet.ι₁ ≫ diag = SSet.const z := by
    have e : SSet.ι₁ ≫ B ◁ side (𝟙 I) (𝟙 I) = SSet.ι₁ ≫ B ◁ side (pt 1) (𝟙 I) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp [side, pt, v]
    unfold diag
    rw [← Category.assoc, e, Category.assoc, hr, cylinderFamilyPrism_one]
  obtain ⟨m, hm⟩ := prism_exists diag h₀ h₁
  obtain ⟨e, he⟩ := prism_exists (SSet.const z : B ⊗ I ⟶ C) (SSet.comp_const _ _) (SSet.comp_const _ _)
  have restrict (i : Fin 3) (j k : Fin 2) :
      B ◁ SSet.stdSimplex.δ i ≫ B ◁ lift (SSet.stdSimplex.σ j) (SSet.stdSimplex.σ k) =
        B ◁ side (if (i,j) = (2,0) then pt 0 else if (i,j) = (0,1) then pt 1 else 𝟙 I)
          (if (i,k) = (2,0) then pt 0 else if (i,k) = (0,1) then pt 1 else 𝟙 I) := by
    rw [← whiskerLeft_comp, CartesianMonoidalCategory.comp_lift, face, face]
  let A : CylinderFamilyTriangle b r m := {
    triangle := B ◁ lift (SSet.stdSimplex.σ (1 : Fin 2)) (SSet.stdSimplex.σ (0 : Fin 2)) ≫ W
    edge₀₁ := by rw [← Category.assoc, restrict]; exact hb
    edge₁₂ := by rw [← Category.assoc, restrict]; exact hr
    edge₀₂ := by rw [← Category.assoc, restrict]; exact hm.symm }
  let L : CylinderFamilyTriangle l e m := {
    triangle := B ◁ lift (SSet.stdSimplex.σ (0 : Fin 2)) (SSet.stdSimplex.σ (1 : Fin 2)) ≫ W
    edge₀₁ := by rw [← Category.assoc, restrict]; exact hl
    edge₁₂ := by rw [← Category.assoc, restrict, he]; exact ht
    edge₀₂ := by rw [← Category.assoc, restrict]; exact hm.symm }
  let R : CylinderFamilyTriangle l e l := {
    triangle := B ◁ SSet.stdSimplex.σ (1 : Fin 2) ≫ cylinderFamilyPrism l
    edge₀₁ := by rw [← Category.assoc, ← whiskerLeft_comp, face]; simp
    edge₁₂ := by
      rw [← Category.assoc, ← whiskerLeft_comp, face, he]
      have hp : B ◁ pt 1 = fst B I ≫ SSet.ι₁ := rfl
      change B ◁ pt 1 ≫ _ = _
      rw [hp, Category.assoc, cylinderFamilyPrism_one, SSet.comp_const]
    edge₀₂ := by rw [← Category.assoc, ← whiskerLeft_comp, face]; simp }
  let := cylinderMappingFiber_kanComplex x z
  let := cylinderMappingFiber_kanComplex x a
  refine Eq.trans (b := toKanHomotopyCategory.map m) ?_ ?_
  · exact (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2
      (L.homotopy_endpoint R.fixedSourceLift R.fixedSourceLift_target _ _ R.fixedSourceLift_zero
        R.fixedSourceLift_one ((toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 rfl).some)
  · exact (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2
      (F.homotopy_endpoint A.fixedSourceLift A.fixedSourceLift_target _ _ A.fixedSourceLift_zero
        A.fixedSourceLift_one h)

variable {K T : SSet.{u}}

private def witnessSquare (w : fatJoin I T ⟶ (ihom K).obj C) :
    (K ⊗ T) ⊗ (I ⊗ I) ⟶ C :=
  lift (fst _ _ ≫ fst _ _) (lift (lift (snd _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _))
    (snd _ _ ≫ snd _ _) ≫ fatJoinCylinder I T) ≫ uncurry w

private theorem square_side (w : fatJoin I T ⟶ (ihom K).obj C) (i : Fin 2) :
    (K ⊗ T) ◁ side (pt i) (𝟙 I) ≫ witnessSquare w =
      (β_ (K ⊗ T) I).hom ≫ (constantDiagramCylinderReorder K T).hom ≫
        uncurry (fatEdgeCylinder i T ≫ w) := by
  rw [uncurry_natural_left, witnessSquare, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  rfl

private theorem square_bottom (w : fatJoin I T ⟶ (ihom K).obj C) :
    (K ⊗ T) ◁ side (𝟙 I) (pt 0) ≫ witnessSquare w =
      (fst K T ▷ I) ≫ uncurry (fatJoinInl I T ≫ w) := by
  let k : (K ⊗ T) ⊗ I ⟶ I ⊗ T := lift (snd _ _) (fst _ _ ≫ snd _ _)
  rw [witnessSquare, ← Category.assoc, uncurry_natural_left, ← Category.assoc]
  congr 1
  change lift (fst _ _ ≫ fst _ _) (k ≫ SSet.ι₀ ≫ fatJoinCylinder I T) = _
  rw [ι₀_fatJoinCylinder]
  rfl

private theorem square_top (w : fatJoin I T ⟶ (ihom K).obj C)
    (hw : fatJoinInr I T ≫ w = SSet.const (SSet.functionSpaceVertexEquiv K C (SSet.const z))) :
    (K ⊗ T) ◁ side (𝟙 I) (pt 1) ≫ witnessSquare w = SSet.const z := by
  let k : (K ⊗ T) ⊗ I ⟶ I ⊗ T := lift (snd _ _) (fst _ _ ≫ snd _ _)
  have h : uncurry (fatJoinInr I T ≫ w) = SSet.const z := by
    rw [hw, uncurry_constantDiagramVertex]
  rw [← SSet.comp_const (fst (K ⊗ T) I) z, ← h, witnessSquare, ← Category.assoc,
    uncurry_natural_left, ← Category.assoc]
  congr 1
  change lift (fst _ _ ≫ fst _ _) (k ≫ SSet.ι₁ ≫ fatJoinCylinder I T) = _
  rw [ι₁_fatJoinCylinder]
  rfl

/-- Compute actual precomposition by a constant cone from a prism with
its first edge given up to homotopy and its second edge fixed. -/
public theorem constantConeComposition_of_triangle [C.Quasicategory]
    (q : HigherToposTheory.simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (hx : colimitConeDiagram q = SSet.const x)
    (f : T ⟶ leftMappingSpace (colimitConeApex q) z)
    {b b' : K ⟶ cylinderMappingFiber x a} {r : T ⟶ cylinderMappingFiber a z}
    {d : T ⟶ (ihom K).obj (cylinderMappingFiber x z)}
    (hb : cylinderFamilyPrism b = uncurry (colimitConeNaturalTransformation q))
    (hr : (cylinderMappingFiberHomEquiv a z r).val = colimitConeApexMappingCylinder q z f)
    (h : toKanHomotopyCategory.map b = toKanHomotopyCategory.map b')
    (F : CylinderFamilyTriangle (fst K T ≫ b') (snd K T ≫ r) (uncurry d)) :
    toKanHomotopyCategory.map (f ≫ constantConeMappingSpaceComposition q hx z) =
      toKanHomotopyCategory.map d := by
  obtain ⟨w, h₀, h₁, hs, hl⟩ := exists_constantConeMappingSpaceCompositionWitness q hx z f
  let := cylinderMappingFiber_kanComplex x a
  let := cylinderMappingFiber_kanComplex x z
  have he : toKanHomotopyCategory.map (fst K T ≫ b) = toKanHomotopyCategory.map (fst K T ≫ b') := by
    rw [Functor.map_comp, h, Functor.map_comp]
  have hu := square_comparison (witnessSquare w)
    (b := fst K T ≫ b) (l := uncurry (f ≫ constantConeMappingSpaceComposition q hx z))
    (by rw [square_bottom, h₀, cylinderFamilyPrism_precomp, hb])
    (by
      rw [square_side, hs, uncurry_curry, cylinderFamilyPrism_precomp, cylinderFamilyPrism, hr]
      rfl)
    (by rw [square_side, cylinderFamilyPrism, hl]) (square_top w h₁)
    ((toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 he).some F
  obtain ⟨H⟩ := (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 hu
  have hc := curryHomotopy H
  rw [curry_uncurry, curry_uncurry] at hc
  exact map_eq_of_homotopy_of_inverts_anodyneExtensions toKanHomotopyCategory
    (fun _ _ _ h ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions h) hc

private theorem prefix_shape (n : ℕ) :
    apexProbeCylinder (Δ[n] : SSet.{u}) ≫ fatJoinCylinderComparison Δ[0] Δ[n] =
      cylinderToPrefixPointJoin n := by
  let e := (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 n).hom
  let g := lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})) (𝟙 _)
  have h₀ : leftCylinderEndpoint 0 (Δ[n] : SSet.{u}) ≫ apexProbeCylinder Δ[n] = g ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · rfl
    · rfl
  have h₁ : leftCylinderEndpoint 1 (Δ[n] : SSet.{u}) ≫ apexProbeCylinder Δ[n] = g ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · rfl
    · rfl
  apply (cancel_mono e).1
  apply standardSimplex_hom_ext_vertices
  rintro ⟨i,t⟩
  obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective i
  suffices leftCylinderEndpoint j Δ[n] ≫ apexProbeCylinder Δ[n] ≫
      fatJoinCylinderComparison Δ[0] Δ[n] = leftCylinderEndpoint j Δ[n] ≫ cylinderToPrefixPointJoin.{u} n by
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (· ≫ e) this) (op ⦋0⦌)) t
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> decide) with rfl | rfl
  · rw [← Category.assoc, h₀, Category.assoc, ι₀_fatJoinCylinderComparison,
      (cylinderToPrefixPointJoin_endpoints n).1, ← Category.assoc]
    exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · rw [← Category.assoc, h₁, Category.assoc, ι₁_fatJoinCylinderComparison,
      (cylinderToPrefixPointJoin_endpoints n).2, ← Category.assoc]
    simp [g]
    rfl

variable (q : HigherToposTheory.simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)

private theorem apex_probe_std (n : ℕ) (f : (Δ[n] : SSet.{u}) ⟶ leftMappingSpace (colimitConeApex q) z) :
    thinConeProbe (simplicialJoinInr K Δ[0] ≫ q) z (f ≫ (colimitConeApexFiberIso q z).inv) =
      (leftMappingSpaceHomEquiv Δ[n] _ _ f).val := by
  have h {a : C _⦋0⦌} {p : (Δ[0] : SSet.{u}) ⟶ C} (hp : p = SSet.const a)
      (g : (Δ[n] : SSet.{u}) ⟶ simplicialUndercategoryFiber p (SSet.const z)) :
      (leftMappingSpaceHomEquiv Δ[n] a z
        (g ≫ (eqToIso (congrArg (fun k ↦ simplicialUndercategoryFiber k (SSet.const z)) hp)).hom ≫
          (simplicialUndercategoryPointFiberIsoLeftMappingSpace a z).hom)).val = thinConeProbe p z g := by
    subst p
    rw [eqToIso.hom, eqToHom_refl, Category.id_comp, leftMappingSpaceHomEquiv_standard_val,
      Category.assoc, simplicialUndercategoryPointFiberIsoLeftMappingSpace_fst, ← Category.assoc,
      thinConeProbe, simplicialUndercategoryHomEquiv_stdSimplex_right, SSet.yonedaEquiv_comp]
    exact simplicialUndercategoryIsoShared_hom_app_right _ _ _
  have he := h (colimitConeApex_const q).symm (f ≫ (colimitConeApexFiberIso q z).inv)
  change (leftMappingSpaceHomEquiv Δ[n] _ _ ((_ ≫ _) ≫ (colimitConeApexFiberIso q z).hom)).val = _ at he
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at he
  exact he.symm

/-- The second leg of the fat-join witness is the ordinary left mapping
cylinder inclusion, on arbitrary parameter objects. -/
public theorem apex_mapping_cylinder (f : T ⟶ leftMappingSpace (colimitConeApex q) z) :
    (cylinderMappingFiberHomEquiv _ _ (f ≫ leftMappingSpaceToCylinderFiber _ _)).val =
      colimitConeApexMappingCylinder q z f := by
  have h (n : ℕ) (k : (Δ[n] : SSet.{u}) ⟶ T) :
      I ◁ k ≫ (cylinderMappingFiberHomEquiv _ _ (f ≫ leftMappingSpaceToCylinderFiber _ _)).val =
        I ◁ k ≫ colimitConeApexMappingCylinder q z f := by
    have hk : I ◁ k ≫ apexProbeCylinder T =
        apexProbeCylinder Δ[n] ≫ ((𝟙 (Δ[0] : SSet.{u}) ⊗ₘ k) ▷ I) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        · rfl
      · rfl
    rw [← cylinderMappingFiberHomEquiv_naturality, ← Category.assoc k,
      leftMappingSpaceToCylinderFiber_computation, ← apex_probe_std, colimitConeApexMappingCylinder,
      ← Category.assoc (I ◁ k), hk, Category.assoc (apexProbeCylinder _), fatJoinCylinderComparison_naturality_assoc,
      ← Category.assoc (apexProbeCylinder _), prefix_shape, thinConeProbe, thinConeProbe,
      Category.assoc k, Category.assoc k,
      simplicialUndercategoryHomEquiv_naturality]
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨i,t⟩
  let k := SSet.yonedaEquiv.symm t
  let e := SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))
  have ht : k.app (op ⦋n⦌) e = t := SSet.yonedaEquiv_symm_app_id t
  rw [← ht]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h n k) (op ⦋n⦌)) ((i,e) : (I ⊗ (Δ[n] : SSet.{u})) _⦋n⦌)

/-- Compare against the specified apex, allowing its identification to
be propositional rather than definitional. -/
public theorem constantConeComposition_at_apex [C.Quasicategory]
    (hx : colimitConeDiagram q = SSet.const x) (ha : colimitConeApex q = a)
    (f : T ⟶ leftMappingSpace a z)
    {b b' : K ⟶ cylinderMappingFiber x a}
    {d : T ⟶ (ihom K).obj (cylinderMappingFiber x z)}
    (hb : cylinderFamilyPrism b = uncurry (colimitConeNaturalTransformation q))
    (h : toKanHomotopyCategory.map b = toKanHomotopyCategory.map b')
    (F : CylinderFamilyTriangle (fst K T ≫ b')
      (snd K T ≫ f ≫ leftMappingSpaceToCylinderFiber _ _) (uncurry d)) :
    toKanHomotopyCategory.map (f ≫ eqToHom (congrArg (fun a ↦ leftMappingSpace a z) ha.symm) ≫
      constantConeMappingSpaceComposition q hx z) = toKanHomotopyCategory.map d := by
  subst a
  rw [eqToHom_refl, Category.id_comp]
  exact constantConeComposition_of_triangle q hx f hb (apex_mapping_cylinder q f) h F

end

end HigherToposTheory.SpacesSliceMapping
