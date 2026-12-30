module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceCoefficientSection
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.GiraudDisjointnessFromDescent
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability

/-!
# Coherent graphs in the actual slice fibration of spaces

The graph of a map of spaces is a section of the pullback of its target to its
source. The construction uses the whole arrow category of spaces and the
actual Cartesian pullback of the terminal-arrow family. Holding the target
fixed makes both endpoints Cartesian in the source variable. The cylinder
on identity maps recovers the counit used in the diagonal construction.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration HigherToposTheory.SliceClassification
open HigherToposTheory.GiraudDisjointness
open scoped Simplicial CategoryTheory.Prod

universe u
namespace HigherToposTheory.ToposShape

noncomputable section

private abbrev I := (Δ[1] : SSet.{u})

private def graphReindex (A : SSet.{u}) : I ⊗ (A ⊗ I) ⟶ I ⊗ (I ⊗ A) :=
  lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMin)
    (lift (snd _ _ ≫ snd _ _) (snd _ _ ≫ fst _ _))

/-- Extend a family of arrows from their source identity arrows to the
terminal arrows at their targets, using the minimum on the arrow coordinates. -/
def actualSliceGraphCylinder {A C : SSet.{u}}
    (j : C ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (e : A ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    A ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  curry (graphReindex A ≫ uncurry (uncurry e ≫ j))

private theorem graphReindex_initial (A : SSet.{u}) :
    (I ◁ SSet.ι₀) ≫ graphReindex A =
      snd I A ≫ leftCylinderEndpoint 0 A ≫ I ◁ leftCylinderEndpoint 0 A := by
  have p₁ : (I ◁ SSet.ι₀) ≫ lift (fst I (A ⊗ I)) (snd I (A ⊗ I) ≫ snd A I) =
      lift (fst I A) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, graphReindex, lift_fst, ← Category.assoc, p₁,
      lift_intervalMin_const_zero]
    simp [leftCylinderEndpoint, SSet.comp_const]
  · simp only [Category.assoc, graphReindex, lift_snd, whiskerLeft_snd]
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.ι₀, SSet.comp_const]

private theorem graphReindex_final (A : SSet.{u}) :
    (I ◁ SSet.ι₁) ≫ graphReindex A = I ◁ leftCylinderEndpoint 1 A := by
  have p₁ : (I ◁ SSet.ι₁) ≫ lift (fst I (A ⊗ I)) (snd I (A ⊗ I) ≫ snd A I) =
      lift (fst I A) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, graphReindex, lift_fst, ← Category.assoc, p₁,
      lift_intervalMin_const_one, whiskerLeft_fst]
  · simp only [Category.assoc, graphReindex, lift_snd, whiskerLeft_snd]
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.ι₁, SSet.comp_const]

private theorem graphReindex_on_source (A : SSet.{u}) :
    leftCylinderEndpoint 0 (A ⊗ I) ≫ graphReindex A =
      (β_ A I).hom ≫ leftCylinderEndpoint 0 (I ⊗ A) := by
  have p₁ : leftCylinderEndpoint 0 (A ⊗ I) ≫
      lift (fst I (A ⊗ I)) (snd I (A ⊗ I) ≫ snd A I) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (snd A I) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, graphReindex, lift_fst, ← Category.assoc, p₁, lift_const_zero_intervalMin]
    simp [leftCylinderEndpoint, SSet.comp_const]
  · rw [Category.assoc, graphReindex, lift_snd]
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]

private abbrev sliceIdentityArrows (C : SSet.{u}) : C ⟶ (ihom I).obj C := curry (snd I C)

private theorem graphCylinder_initial {A C : SSet.{u}}
    (j : C ⟶ (ihom I).obj C) (e : A ⟶ (ihom I).obj C)
    (hj : j ≫ arrowEndpoint C 0 = 𝟙 C) :
    SSet.ι₀ ≫ actualSliceGraphCylinder j e = e ≫ arrowEndpoint C 0 ≫ sliceIdentityArrows C := by
  let x := e ≫ arrowEndpoint C 0
  have hx₀ : leftCylinderEndpoint 0 A ≫ uncurry e = x := by
    rw [← curry_arrowEndpoint, curry_uncurry]
  have hx₁ : (I ◁ leftCylinderEndpoint 0 A) ≫ uncurry (uncurry e ≫ j) = uncurry (x ≫ j) := by
    rw [← uncurry_natural_left, ← Category.assoc, hx₀]
  have hx₂ : leftCylinderEndpoint 0 A ≫ uncurry (x ≫ j) = x := by
    rw [← curry_arrowEndpoint, curry_uncurry, Category.assoc, hj, Category.comp_id]
  apply uncurry_injective
  rw [actualSliceGraphCylinder, uncurry_natural_left, uncurry_curry,
    ← Category.assoc (I ◁ SSet.ι₀), graphReindex_initial]
  simp only [Category.assoc, hx₁, hx₂]
  change snd I A ≫ x = uncurry (x ≫ sliceIdentityArrows C)
  rw [uncurry_natural_left, sliceIdentityArrows, uncurry_curry, whiskerLeft_snd]

private theorem graphCylinder_final {A C : SSet.{u}}
    (j : C ⟶ (ihom I).obj C) (e : A ⟶ (ihom I).obj C) :
    SSet.ι₁ ≫ actualSliceGraphCylinder j e = e ≫ arrowEndpoint C 1 ≫ j := by
  apply uncurry_injective
  rw [actualSliceGraphCylinder, uncurry_natural_left, uncurry_curry, ← Category.assoc, graphReindex_final,
    ← uncurry_natural_left, ← Category.assoc, ← curry_arrowEndpoint, curry_uncurry, Category.assoc]

private theorem graphCylinder_source {A C : SSet.{u}}
    (j : C ⟶ (ihom I).obj C) (e : A ⟶ (ihom I).obj C)
    (hj : j ≫ arrowEndpoint C 0 = 𝟙 C) :
    actualSliceGraphCylinder j e ≫ arrowEndpoint C 0 = (β_ A I).hom ≫ uncurry e := by
  rw [actualSliceGraphCylinder, curry_arrowEndpoint, ← Category.assoc, graphReindex_on_source,
    Category.assoc, ← curry_arrowEndpoint, curry_uncurry, Category.assoc, hj, Category.comp_id]

private theorem graphCylinder_natural {A B C : SSet.{u}}
    (ρ : B ⟶ A) (j : C ⟶ (ihom I).obj C) (e : A ⟶ (ihom I).obj C) :
    (ρ ▷ I) ≫ actualSliceGraphCylinder j e = actualSliceGraphCylinder j (ρ ≫ e) := by
  have hR : (I ◁ (ρ ▷ I)) ≫ graphReindex A = graphReindex B ≫ (I ◁ (I ◁ ρ)) := by
    ext n ⟨t, b, s⟩ <;> rfl
  apply uncurry_injective
  rw [actualSliceGraphCylinder, actualSliceGraphCylinder, uncurry_natural_left, uncurry_curry, uncurry_curry,
    ← Category.assoc, hR, Category.assoc, ← uncurry_natural_left, ← Category.assoc, ← uncurry_natural_left]

private theorem graphCylinder_identity {C : SSet.{u}} (j : C ⟶ (ihom I).obj C) :
    actualSliceGraphCylinder j (sliceIdentityArrows C) = uncurry (actualSliceArrowCounit j) := by
  let D := (ihom I).obj C
  let m (A : SSet.{u}) : I ⊗ (A ⊗ I) ⟶ I ⊗ A :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMin) (snd _ _ ≫ fst _ _)
  have h₀ : graphReindex C ≫ I ◁ snd I C = m C := by
    ext n ⟨t, c, s⟩ <;> rfl
  have h₁ : (I ◁ (j ▷ I)) ≫ m D = m C ≫ (I ◁ j) := by
    ext n ⟨t, c, s⟩ <;> rfl
  apply uncurry_injective
  calc
    uncurry (actualSliceGraphCylinder j (sliceIdentityArrows C)) = m C ≫ uncurry j := by
      rw [actualSliceGraphCylinder, uncurry_curry, sliceIdentityArrows, uncurry_curry, uncurry_natural_left,
        ← Category.assoc, h₀]
    _ = uncurry (uncurry (actualSliceArrowCounit j)) := by
      rw [actualSliceArrowCounit, uncurry_curry, uncurry_natural_left, uncurry_curry, ← Category.assoc]
      change m C ≫ uncurry j = (I ◁ (j ▷ I) ≫ m D) ≫ (ihom.ev I).app C
      rw [h₁, Category.assoc]
      rfl

/-- The diagonal restriction of the actual graph cylinder is exactly the
identity-arrow counit of the actual terminal family. -/
theorem actualSliceGraphCylinder_restrictIdentity {C : SSet.{u}} (j : C ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    curry (actualSliceGraphCylinder j (𝟙 ((ihom (Δ[1] : SSet.{u})).obj C))) ≫ (pre (curry (snd (Δ[1] : SSet.{u}) C))).app
        ((ihom (Δ[1] : SSet.{u})).obj C) =
      actualSliceArrowCounit j := by
  apply uncurry_injective
  change uncurry (curry (actualSliceGraphCylinder j (𝟙 ((ihom I).obj C))) ≫
    (pre (sliceIdentityArrows C)).app ((ihom I).obj C)) = _
  rw [uncurry_pre_app, uncurry_curry, graphCylinder_natural, Category.comp_id,
    graphCylinder_identity]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_triangle_of_final_target
    {X : SSet.{u}} {y : X _⦋0⦌} (hy : IsFinal X y) (e a b : I ⟶ X)
    (ha : stdSimplex.δ 0 ≫ a = SSet.const y) (hb : stdSimplex.δ 0 ≫ b = SSet.const y)
    (ha₀ : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ e)
    (hb₀ : stdSimplex.δ 1 ≫ b = stdSimplex.δ 0 ≫ e) :
    ∃ t : (Δ[2] : SSet.{u}) ⟶ X,
      stdSimplex.δ 2 ≫ t = e ∧ stdSimplex.δ 1 ≫ t = a ∧ stdSimplex.δ 0 ≫ t = b := by
  let P : (Δ[0] : SSet.{u}) ⟶ X := SSet.const y
  let A := simplicialOvercategory P
  let q := simplicialOvercategoryProjection P
  let iso00 := simplicialJoinStdIso.{u} 0 0
  let iso10 := simplicialJoinStdIso.{u} 1 0
  have i₀ : HigherToposTheory.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ iso00.hom =
      stdSimplex.δ (1 : Fin 2) := by
    rw [simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rfl
  have i₁ : HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ iso00.hom =
      stdSimplex.δ (0 : Fin 2) := by
    rw [simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rfl
  have i₂ : HigherToposTheory.simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫ iso10.hom =
      stdSimplex.δ (2 : Fin 3) := by
    rw [simplicialJoinStdIso_inl]
    change _ = stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
    congr 1
    ext j
    fin_cases j <;> rfl
  let c (f : I ⟶ X) (hf : stdSimplex.δ 0 ≫ f = P) : (Δ[0] : SSet.{u}) ⟶ A :=
    (simplicialOvercategoryHomEquiv P Δ[0]).symm
      ⟨iso00.hom ≫ f, by rw [← Category.assoc, i₁, hf]⟩
  have hc (f : I ⟶ X) (hf : stdSimplex.δ 0 ≫ f = P) :
      c f hf ≫ q = stdSimplex.δ 1 ≫ f := by
    change c f hf ≫ simplicialOvercategoryProjection P = _
    rw [simplicialOvercategoryProjection_homEquiv]
    simp only [c, Equiv.apply_symm_apply]
    rw [← Category.assoc, i₀]
  let boundary := boundaryOneOfVertices (SSet.yonedaEquiv (c a ha)) (SSet.yonedaEquiv (c b hb))
  have sq : CommSq boundary (SSet.boundary 1).ι q e := ⟨by
    apply SSet.boundary.hom_ext
    intro i
    rw [← Category.assoc, ← Category.assoc, SSet.boundary.ι_ι]
    change SSet.boundary.ι i ≫ boundary ≫ q = _
    rw [← Category.assoc, boundaryOneOfVertices_face]
    fin_cases i
    · change c b hb ≫ q = stdSimplex.δ 0 ≫ e
      rw [hc b hb, hb₀]
    · change c a ha ≫ q = stdSimplex.δ 1 ≫ e
      rw [hc a ha, ha₀]⟩
  have hq : trivialKanFibrations q := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection y).1 hy
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hq
  obtain ⟨L⟩ := ((hq _ (MorphismProperty.monomorphisms.infer_property _)).sq_hasLift sq).exists_lift
  let H := (simplicialOvercategoryHomEquiv P Δ[1]) L.l
  let t := iso10.inv ≫ H.val
  have ht₂ : stdSimplex.δ 2 ≫ t = e := by
    change stdSimplex.δ 2 ≫ iso10.inv ≫ H.val = _
    rw [← i₂, Category.assoc, Iso.hom_inv_id_assoc, ← simplicialOvercategoryProjection_homEquiv]
    exact L.fac_right
  have hι (i : Fin 2) : stdSimplex.δ i ≫ L.l = if i = 0 then c b hb else c a ha := by
    rw [← SSet.boundary.ι_ι, Category.assoc, L.fac_left, boundaryOneOfVertices_face]
  have hₜ (i : Fin 2) : stdSimplex.δ i.castSucc ≫ t =
      if i = 0 then b else a := by
    have hn := simplicialJoinStdIso_naturality (SimplexCategory.δ i) (𝟙 ⦋0⦌)
    have hδ : stdSimplex.δ i.castSucc ≫ iso10.inv =
        iso00.inv ≫ HigherToposTheory.simplicialJoinBifunctor.map
          (Prod.mkHom (stdSimplex.δ i) (𝟙 (Δ[0] : SSet.{u}))) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      apply (cancel_epi iso00.hom).1
      rw [Iso.hom_inv_id_assoc]
      have hEmbed : stdSimplex.map
          (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌)) =
          stdSimplex.δ i.castSucc := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.objEquiv.injective
        ext t
        fin_cases i <;> fin_cases t <;> rfl
      rw [hEmbed, CategoryTheory.Functor.map_id] at hn
      exact hn.symm
    change stdSimplex.δ i.castSucc ≫ iso10.inv ≫ H.val = _
    rw [← Category.assoc, hδ, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality,
      hι]
    split
    · change iso00.inv ≫ ((simplicialOvercategoryHomEquiv P Δ[0]) (c b hb)).val = b
      simp only [c, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
    · change iso00.inv ≫ ((simplicialOvercategoryHomEquiv P Δ[0]) (c a ha)).val = a
      simp only [c, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
  exact ⟨t, ht₂, by simpa using hₜ 1, by simpa using hₜ 0⟩

private theorem curry_graphCylinder_initial {A C : SSet.{u}}
    (j : C ⟶ (ihom I).obj C) (e : A ⟶ (ihom I).obj C)
    (hj : j ≫ arrowEndpoint C 0 = 𝟙 C) :
    stdSimplex.δ 1 ≫ curry (actualSliceGraphCylinder j e) =
      functionSpaceDiagramPoint (e ≫ arrowEndpoint C 0 ≫ sliceIdentityArrows C) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry]
  have hi : (A ◁ stdSimplex.δ (1 : Fin 2)) = fst A (Δ[0] : SSet.{u}) ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
  have hc : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  conv_rhs => rw [← Category.id_comp (functionSpaceDiagramPoint _), ← hc, uncurry_functionSpaceDiagramPoint]
  rw [hi, Category.assoc, graphCylinder_initial j e hj]

private theorem curry_graphCylinder_final {A C : SSet.{u}}
    (j : C ⟶ (ihom I).obj C) (e : A ⟶ (ihom I).obj C) :
    stdSimplex.δ 0 ≫ curry (actualSliceGraphCylinder j e) =
      functionSpaceDiagramPoint (e ≫ arrowEndpoint C 1 ≫ j) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry]
  have hi : (A ◁ stdSimplex.δ (0 : Fin 2)) = fst A (Δ[0] : SSet.{u}) ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  have hc : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  conv_rhs => rw [← Category.id_comp (functionSpaceDiagramPoint _), ← hc, uncurry_functionSpaceDiagramPoint]
  rw [hi, Category.assoc, graphCylinder_final]

private theorem functionSpaceDiagramPoint_map {A C D : SSet.{u}} (j : A ⟶ C) (p : C ⟶ D) :
    functionSpaceDiagramPoint j ≫ (ihom A).map p = functionSpaceDiagramPoint (j ≫ p) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  exact functionSpaceVertexEquiv_post j p

private theorem functionSpaceDiagramPoint_pre {A B C : SSet.{u}} (g : B ⟶ C) (k : A ⟶ B) :
    functionSpaceDiagramPoint g ≫ (pre k).app C = functionSpaceDiagramPoint (k ≫ g) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  exact functionSpaceVertexEquiv_pre k g

private theorem swapFamily_face {A C : SSet.{u}}
    (j : A ⟶ (ihom I).obj C) (i : Fin 2) :
    stdSimplex.δ i.rev ≫ swapFamily j =
      functionSpaceDiagramPoint (j ≫ arrowEndpoint C i) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  have he : SSet.yonedaEquiv (stdSimplex.δ.{u} i.rev) = stdSimplex.obj₀Equiv.symm i := by
    apply stdSimplex.obj₀Equiv.injective
    fin_cases i <;> rfl
  rw [he, swapFamily_app]
  rfl

private theorem graphMiddle_eq {A E : SSet.{u}}
    (t : (Δ[2] : SSet.{u}) ⟶ (ihom A).obj E) :
    SSet.ι₁ ≫ uncurry (stdSimplex.δ 2 ≫ t) =
      SSet.ι₀ ≫ uncurry (stdSimplex.δ 0 ≫ t) := by
  let v : A ⟶ A ⊗ (Δ[0] : SSet.{u}) :=
    lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A)
  have h₀ : (SSet.ι₀ : A ⟶ A ⊗ I) = v ≫ (A ◁ stdSimplex.δ (1 : Fin 2)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [v]
    · simp [v, SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
  have h₁ : (SSet.ι₁ : A ⟶ A ⊗ I) = v ≫ (A ◁ stdSimplex.δ (0 : Fin 2)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [v]
    · simp [v, SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  have hmid : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rfl
  rw [h₁, h₀, Category.assoc, Category.assoc, ← uncurry_natural_left,
    ← uncurry_natural_left, ← Category.assoc (stdSimplex.δ (0 : Fin 2)),
    ← Category.assoc (stdSimplex.δ (1 : Fin 2)), hmid]

private theorem uncurry_graph_initial {A E : SSet.{u}} (t : (Δ[2] : SSet.{u}) ⟶ (ihom A).obj E)
    (g : A ⟶ E)
    (h : stdSimplex.δ 1 ≫ (stdSimplex.δ 1 ≫ t) = functionSpaceDiagramPoint g) :
    SSet.ι₀ ≫ uncurry (stdSimplex.δ 2 ≫ t) = g := by
  let v : A ⟶ A ⊗ (Δ[0] : SSet.{u}) :=
    lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A)
  have h₀ : (SSet.ι₀ : A ⟶ A ⊗ I) = v ≫ (A ◁ stdSimplex.δ (1 : Fin 2)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [v]
    · simp [v, SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
  have hdiag : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rfl
  rw [h₀, Category.assoc, ← uncurry_natural_left, ← Category.assoc (stdSimplex.δ (1 : Fin 2)),
    hdiag, Category.assoc, h]
  have hc : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hu := uncurry_functionSpaceDiagramPoint g (Δ[0] : SSet.{u})
  rw [hc, Category.id_comp] at hu
  rw [hu, ← Category.assoc]
  rw [show v ≫ fst A (Δ[0] : SSet.{u}) = 𝟙 A from lift_fst _ _, Category.id_comp]

/-- The far endpoint of the vertical edge in the graph triangle is the
first endpoint of the specified Cartesian pullback cylinder, restricted
along its bivariate parameter. -/
theorem actualSliceGraphTriangle_target {A B E : SSet.{u}}
    (l : (Δ[1] : SSet.{u}) ⟶ (ihom B).obj E)
    (r : A ⟶ B) (t : (Δ[2] : SSet.{u}) ⟶ (ihom A).obj E)
    (h : stdSimplex.δ 0 ≫ t = l ≫ (pre r).app E) :
    SSet.ι₁ ≫ uncurry (stdSimplex.δ 2 ≫ t) = r ≫ SSet.ι₀ ≫ uncurry l := by
  rw [graphMiddle_eq t, h, uncurry_pre_app, ← Category.assoc, SSet.ι₀_comp, Category.assoc]

/-- Construct the graph triangle for specified terminal-arrow and Cartesian
pullback families. These witnesses also determine the fixed-coefficient
inverse-image functors. -/
theorem exists_actualSliceGraphTriangle :
    let C := spaces.{u}
    let E := (ihom (Δ[1] : SSet.{u + 1})).obj C
    let p := targetEval C
    let q := (ihom E).map p
    let a := arrowEndpoint C 0
    let r := lift a p
    ∀ (j : C ⟶ E) (l : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (C ⊗ C)).obj E),
      j ≫ a = 𝟙 C →
      j ≫ p = SSet.const (spaces.ofKan onePointSpace.{u}) →
      stdSimplex.δ 0 ≫ l = functionSpaceDiagramPoint (snd C C ≫ j) →
      l ≫ (ihom (C ⊗ C)).map p = swapFamily (fst C C ≫ j) →
      IsCartesianEdge ((ihom (C ⊗ C)).map p) l →
      (∀ (k : C _⦋0⦌) (f : (Δ[1] : SSet.{u + 1}) ⟶ C),
        IsCartesianEdge p (lift f (SSet.const k) ≫ SSet.ι₀ ≫ uncurry l)) →
      ∃ t : (Δ[2] : SSet.{u + 1}) ⟶ (ihom E).obj E,
        stdSimplex.δ 0 ≫ t = l ≫ (pre r).app E ∧
        stdSimplex.δ 1 ≫ t = curry (actualSliceGraphCylinder j (𝟙 E)) ∧
        (stdSimplex.δ 1 ≫ t) ≫ (ihom E).map a = swapFamily (𝟙 E) ∧
        stdSimplex.δ 2 ≫ t ≫ q = stdSimplex.σ 0 ≫ functionSpaceDiagramPoint a ∧
        SSet.ι₀ ≫ uncurry (stdSimplex.δ 2 ≫ t) = a ≫ curry (snd (Δ[1] : SSet.{u + 1}) C) ∧
        (∀ f : (Δ[1] : SSet.{u + 1}) ⟶ E,
          IsCartesianEdge p (f ≫ SSet.ι₀ ≫ uncurry (stdSimplex.δ 2 ≫ t))) ∧
        (∀ (K : C _⦋0⦌) (f : (Δ[1] : SSet.{u + 1}) ⟶ E),
          f ≫ p = SSet.const K →
          IsCartesianEdge p (f ≫ SSet.ι₁ ≫ uncurry (stdSimplex.δ 2 ≫ t))) := by
  intro C E p q a r j l hj₀ hj₁ hl₀ hlq hl hcart
  let A := C ⊗ C
  let lp := l ≫ (pre r).app E
  let h := curry (actualSliceGraphCylinder j (𝟙 E))
  have hp := isCartesianFibration_targetEval isInfinityTopos_spaces.{u}
  have hc : IsCartesianEdge q lp := by
    apply (isCartesianEdge_ihom_map_iff hp E _).2
    intro z
    change IsCartesianEdge p (lp ≫ evalAtVertex z E)
    rw [show lp = _ from rfl, Category.assoc, pre_evaluation]
    exact (isCartesianEdge_ihom_map_iff hp A l).1 hl _
  have hlp : lp ≫ q = swapFamily (a ≫ j) := by
    change l ≫ (pre r).app E ≫ q = _
    have hPre : (pre r).app E ≫ q = (ihom A).map p ≫ (pre r).app C :=
      ((pre r).naturality p).symm
    rw [hPre, ← Category.assoc, hlq, swapFamily_pre, ← Category.assoc, lift_fst]
  have hLast : stdSimplex.δ 0 ≫ lp = functionSpaceDiagramPoint (p ≫ j) := by
    change stdSimplex.δ 0 ≫ l ≫ (pre r).app E = _
    rw [← Category.assoc, hl₀, functionSpaceDiagramPoint_pre, ← Category.assoc, lift_snd]
  have hh₀ : stdSimplex.δ 1 ≫ h = functionSpaceDiagramPoint (a ≫ sliceIdentityArrows C) := by
    dsimp only [h]
    rw [curry_graphCylinder_initial j _ hj₀, Category.id_comp]
  have hh₁ : stdSimplex.δ 0 ≫ h = functionSpaceDiagramPoint (p ≫ j) := by
    dsimp only [h]
    rw [curry_graphCylinder_final, Category.id_comp]
  let z := functionSpaceVertexEquiv E C (SSet.const (spaces.ofKan onePointSpace.{u}))
  let : ((ihom E).obj C).Quasicategory := functorSimplicialSet_quasicategory E C
  have hz : IsFinal ((ihom E).obj C) z :=
    isFinal_functor_of_pointwise fun v ↦ by
      dsimp only [z]
      rw [evalAtVertex_app_functionSpaceVertexEquiv]
      exact isFinal_onePointSpace.{u}
  let s : (Δ[1] : SSet.{u + 1}) ⟶ (ihom E).obj C :=
    stdSimplex.σ 0 ≫ functionSpaceDiagramPoint a
  have hs (i : Fin 2) : stdSimplex.δ i ≫ s = functionSpaceDiagramPoint a := by
    have H : stdSimplex.δ i ≫ stdSimplex.σ 0 = 𝟙 (Δ[0] : SSet.{u + 1}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    dsimp only [s]
    rw [← Category.assoc, H, Category.id_comp]
  have hph₁ : stdSimplex.δ 0 ≫ (h ≫ q) = SSet.const z := by
    change stdSimplex.δ 0 ≫ h ≫ (ihom E).map p = _
    rw [← Category.assoc, hh₁, functionSpaceDiagramPoint_map, Category.assoc, hj₁, SSet.comp_const]
    rfl
  have hpl₁ : stdSimplex.δ 0 ≫ (lp ≫ q) = SSet.const z := by
    rw [hlp]
    change stdSimplex.δ ((1 : Fin 2).rev) ≫ swapFamily (a ≫ j) = _
    rw [swapFamily_face (a ≫ j) 1, Category.assoc]
    have heval : arrowEndpoint C 1 = p := rfl
    rw [heval, hj₁, SSet.comp_const]
    rfl
  have hph₀ : stdSimplex.δ 1 ≫ (h ≫ q) = stdSimplex.δ 1 ≫ s := by
    change stdSimplex.δ 1 ≫ h ≫ (ihom E).map p = _
    have hId : sliceIdentityArrows C ≫ p = 𝟙 C := by
      change sliceIdentityArrows C ≫ arrowEndpoint C 1 = _
      rw [sliceIdentityArrows, curry_arrowEndpoint, leftCylinderEndpoint, lift_snd]
    rw [← Category.assoc, hh₀, functionSpaceDiagramPoint_map, Category.assoc,
      hId, Category.comp_id, hs]
  have hpl₀ : stdSimplex.δ 1 ≫ (lp ≫ q) = stdSimplex.δ 0 ≫ s := by
    rw [hlp]
    change stdSimplex.δ ((0 : Fin 2).rev) ≫ swapFamily (a ≫ j) = _
    rw [swapFamily_face (a ≫ j) 0, Category.assoc]
    have heval : arrowEndpoint C 0 = a := rfl
    rw [heval, hj₀, Category.comp_id, hs]
  obtain ⟨c, hc₂, hc₁, hc₀⟩ := exists_triangle_of_final_target hz s (h ≫ q) (lp ≫ q)
    hph₁ hpl₁ hph₀ hpl₀
  obtain ⟨t, ht₀, ht₁, htp⟩ := hc.exists_triangle h
    (hh₁.trans hLast.symm) c hc₀ hc₁
  have hInitial : SSet.ι₀ ≫ uncurry (stdSimplex.δ 2 ≫ t) = a ≫ sliceIdentityArrows C := by
    apply uncurry_graph_initial
    rw [ht₁, hh₀]
  refine ⟨t, ht₀, ht₁, ?_, ?_, hInitial, ?_, ?_⟩
  · rw [ht₁]
    apply uncurry_injective
    change uncurry (curry (actualSliceGraphCylinder j (𝟙 E)) ≫ (ihom E).map (arrowEndpoint C 0)) = _
    rw [uncurry_natural_right, uncurry_curry, graphCylinder_source j _ hj₀, swapFamily,
      uncurry_curry]
  · rw [htp, hc₂]
  · intro f
    rw [hInitial]
    apply (isCartesianEdge_targetEval_iff_isPullbackSquare isInfinityTopos_spaces _).2
    rw [← Category.assoc, sliceIdentityArrows, uncurry_natural_left, uncurry_curry, whiskerLeft_snd]
    exact isPullbackSquare_snd_comp _
  · intro K f hf
    have hf' : f ≫ r = lift (f ≫ a) (SSet.const K) := by
      change f ≫ lift a p = _
      rw [CartesianMonoidalCategory.comp_lift, hf]
    rw [actualSliceGraphTriangle_target l r t ht₀, ← Category.assoc f r, hf']
    exact hcart K (f ≫ a)

/-- On the full family of maps of spaces, the graph gives a vertical section
of the actual pullback with base the source and coefficient the target. -/
theorem exists_actualSliceGraphSections :
    let C := spaces.{u}
    let E := (ihom (Δ[1] : SSet.{u + 1})).obj C
    let p := targetEval C
    let q := (ihom E).map p
    let a := arrowEndpoint C 0
    let r := lift a p
    ∃ (j : C ⟶ E) (l : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (C ⊗ C)).obj E)
        (t : (Δ[2] : SSet.{u + 1}) ⟶ (ihom E).obj E),
      j ≫ a = 𝟙 C ∧ j ≫ p = SSet.const (spaces.ofKan onePointSpace.{u}) ∧
      l ≫ (ihom (C ⊗ C)).map p = swapFamily (fst C C ≫ j) ∧
      IsCartesianEdge ((ihom (C ⊗ C)).map p) l ∧
      stdSimplex.δ 0 ≫ t = l ≫ (pre r).app E ∧
      stdSimplex.δ 1 ≫ t = curry (actualSliceGraphCylinder j (𝟙 E)) ∧
      (stdSimplex.δ 1 ≫ t) ≫ (ihom E).map a = swapFamily (𝟙 E) ∧
      stdSimplex.δ 2 ≫ t ≫ q = stdSimplex.σ 0 ≫ functionSpaceDiagramPoint a ∧
      SSet.ι₀ ≫ uncurry (stdSimplex.δ 2 ≫ t) = a ≫ curry (snd (Δ[1] : SSet.{u + 1}) C) ∧
      (∀ (f : (Δ[1] : SSet.{u + 1}) ⟶ E),
        IsCartesianEdge p (f ≫ SSet.ι₀ ≫ uncurry (stdSimplex.δ 2 ≫ t))) ∧
      (∀ (K : C _⦋0⦌) (f : (Δ[1] : SSet.{u + 1}) ⟶ E),
        f ≫ p = SSet.const K →
        IsCartesianEdge p (f ≫ SSet.ι₁ ≫ uncurry (stdSimplex.δ 2 ≫ t))) := by
  intro C E p q a r
  obtain ⟨j, l, t₀, hj₀, hj₁, hl₀, hlq, hl, hcart, ht⟩ :=
    exists_coherentActualSliceCoefficientSection.{u}
  obtain ⟨t, ht⟩ := exists_actualSliceGraphTriangle.{u} j l hj₀ hj₁ hl₀ hlq hl hcart
  exact ⟨j, l, t, hj₀, hj₁, hlq, hl, ht⟩

private theorem pre_app_comp_pre_app {A B C E : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (pre g).app E ≫ (pre f).app E = (pre (f ≫ g)).app E := by
  have hPre {X Y : SSet.{u}} (h : X ⟶ Y) :
      uncurry ((pre h).app E) = (h ▷ (ihom Y).obj E) ≫ (ihom.ev Y).app E := by
    rw [← Category.id_comp ((pre h).app E), uncurry_pre_app, uncurry_id_eq_ev]
  apply uncurry_injective
  rw [uncurry_pre_app, hPre, hPre, ← Category.assoc, ← comp_whiskerRight]

/-- Restricting the actual graph triangle to identity arrows gives a diagonal
triangle for the same Cartesian coefficient cylinder. -/
theorem actualSliceGraphTriangle_restrictIdentity {C : SSet.{u}} :
    let I := (Δ[1] : SSet.{u})
    let E := (ihom I).obj C
    let a := arrowEndpoint C 0
    let p := arrowEndpoint C 1
    let r := lift a p
    let d : C ⟶ E := curry (snd I C)
    ∀ (j : C ⟶ E) (l : I ⟶ (ihom (C ⊗ C)).obj E)
      (t : (Δ[2] : SSet.{u}) ⟶ (ihom E).obj E),
      stdSimplex.δ 0 ≫ t = l ≫ (pre r).app E →
      stdSimplex.δ 1 ≫ t = curry (actualSliceGraphCylinder j (𝟙 E)) →
      stdSimplex.δ 2 ≫ t ≫ (ihom E).map p = stdSimplex.σ 0 ≫ functionSpaceDiagramPoint a →
      let t' := t ≫ (pre d).app E
      stdSimplex.δ 0 ≫ t' = l ≫ (pre (lift (𝟙 C) (𝟙 C))).app E ∧
      stdSimplex.δ 1 ≫ t' = actualSliceArrowCounit j ∧
      stdSimplex.δ 2 ≫ t' ≫ (ihom C).map p = stdSimplex.σ 0 ≫ functionSpaceDiagramPoint (𝟙 C) := by
  intro I E a p r d j l t h₀ h₁ h₂ t'
  have hd₀ : d ≫ a = 𝟙 C := by
    change curry (snd I C) ≫ arrowEndpoint C 0 = _
    rw [curry_arrowEndpoint, leftCylinderEndpoint, lift_snd]
  have hd₁ : d ≫ p = 𝟙 C := by
    change curry (snd I C) ≫ arrowEndpoint C 1 = _
    rw [curry_arrowEndpoint, leftCylinderEndpoint, lift_snd]
  have hr : d ≫ r = lift (𝟙 C) (𝟙 C) := by
    change d ≫ lift a p = _
    rw [CartesianMonoidalCategory.comp_lift, hd₀, hd₁]
  refine ⟨?_, ?_, ?_⟩
  · change stdSimplex.δ 0 ≫ t ≫ (pre d).app E = _
    rw [← Category.assoc (stdSimplex.δ 0), h₀, Category.assoc, pre_app_comp_pre_app, hr]
  · change stdSimplex.δ 1 ≫ t ≫ (pre d).app E = _
    rw [← Category.assoc (stdSimplex.δ 1), h₁]
    exact actualSliceGraphCylinder_restrictIdentity j
  · change stdSimplex.δ 2 ≫ (t ≫ (pre d).app E) ≫ (ihom C).map p = _
    have hNat : (pre d).app E ≫ (ihom C).map p = (ihom E).map p ≫ (pre d).app C :=
      ((pre d).naturality p).symm
    rw [Category.assoc t, hNat, ← Category.assoc t, ← Category.assoc (stdSimplex.δ 2),
      h₂, Category.assoc, functionSpaceDiagramPoint_pre, hd₀]

end
end HigherToposTheory.ToposShape
