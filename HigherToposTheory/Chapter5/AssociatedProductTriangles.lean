module

public import HigherToposTheory.Chapter4.FixedTargetSliceComparison
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherToposTheory.Chapter2.SimplicialCorrespondences
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import LeanFormalizations.Quasicategories.FirstOuterHornPrism
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Product triangles for the representability criterion

The parameter in HTT Lemma 5.2.4.1 is represented using the internal hom out of
the actual standard 2-simplex. The two restrictions use fixed-target arrow
fibers and retain the full product-cylinder data.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty SSet
open LeanFormalizations.Quasicategories (arrowEndpoint arrowEndpoint_postcomp
  curry_arrowEndpoint leftCylinderEndpoint stdSimplex_hom_ext_on_vertices)
open scoped Simplicial

universe u

namespace HigherToposTheory.IntervalCorrespondence

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C D : SSet.{u}} (M : IntervalCorrespondence C D) {F : C ⟶ D}

abbrev productTriangleBottom : (Δ[1] : SSet.{u}) ⟶ Δ[2] := stdSimplex.δ (2 : Fin 3)
abbrev productTriangleApex : (Δ[0] : SSet.{u}) ⟶ Δ[2] := stdSimplex.map (SimplexCategory.δ (0 : Fin 2) ≫
  SimplexCategory.δ (0 : Fin 3))

private abbrev transposedCylinder (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) :=
  (β_ (Δ[1] : SSet.{u}) C).hom ≫ H.hom

private abbrev rawRestrictions (T : SSet.{u}) :
    (ihom (Δ[2] : SSet.{u})).obj T ⟶ (ihom (Δ[1] : SSet.{u})).obj T ⊗ (ihom (Δ[0] : SSet.{u})).obj T :=
  lift ((pre productTriangleBottom).app T) ((pre productTriangleApex).app T)

private abbrev rawConstraints
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D) :
    C ⟶ (ihom (Δ[1] : SSet.{u})).obj M.total ⊗ (ihom (Δ[0] : SSet.{u})).obj M.total :=
  lift (curry (transposedCylinder M H)) (curry (fst _ _ ≫ d ≫ M.targetInclusion))

/-- The parameter simplicial set for literal product triangles with prescribed bottom and apex. -/
def rawComma (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D) :
    SSet.{u} :=
  pullback (rawRestrictions M.total) (rawConstraints M H d)

/-- The parameter in the original source of the associated cylinder. -/
def rawCommaParameter
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D) :
    rawComma M H d ⟶ C :=
  pullback.snd _ _

private def rawBody
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    {K : SSet.{u}} (k : K ⟶ rawComma M H d) : (Δ[2] : SSet.{u}) ⊗ K ⟶ M.total :=
  uncurry (k ≫ pullback.fst _ _)

/-- The literal product triangle classified by a probe. -/
def rawCommaTriangle
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    {K : SSet.{u}} (k : K ⟶ rawComma M H d) : K ⊗ (Δ[2] : SSet.{u}) ⟶ M.total :=
  (β_ K (Δ[2] : SSet.{u})).hom ≫ rawBody M H d k

private theorem rawBody_bottom
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    {K : SSet.{u}} (k : K ⟶ rawComma M H d) :
    productTriangleBottom ▷ K ≫ rawBody M H d k =
      (Δ[1] : SSet.{u}) ◁ (k ≫ rawCommaParameter M H d) ≫ transposedCylinder M H := by
  apply curry_injective
  rw [← curry_pre_app, rawBody, curry_uncurry, curry_natural_left, Category.assoc]
  have h := congrArg (fun f => f ≫ fst _ _)
    (pullback.condition (f := rawRestrictions M.total) (g := rawConstraints M H d))
  simp only [rawRestrictions, rawConstraints, Category.assoc, lift_fst] at h
  simpa only [rawCommaParameter, Category.assoc] using congrArg (k ≫ ·) h

private theorem rawBody_apex
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    {K : SSet.{u}} (k : K ⟶ rawComma M H d) :
    productTriangleApex ▷ K ≫ rawBody M H d k = fst _ _ ≫ d ≫ M.targetInclusion := by
  apply curry_injective
  rw [← curry_pre_app, rawBody, curry_uncurry, Category.assoc]
  have h := congrArg (fun f => f ≫ snd _ _)
    (pullback.condition (f := rawRestrictions M.total) (g := rawConstraints M H d))
  have hconst :
      (Δ[0] : SSet.{u}) ◁ (k ≫ rawCommaParameter M H d) ≫ fst Δ[0] C = fst Δ[0] K :=
    whiskerLeft_fst _ _
  simp only [rawRestrictions, rawConstraints, Category.assoc, lift_snd] at h
  calc
    _ = (k ≫ rawCommaParameter M H d) ≫ curry (fst Δ[0] C ≫ d ≫ M.targetInclusion) := by
      simpa only [rawCommaParameter, Category.assoc] using congrArg (k ≫ ·) h
    _ = _ := by rw [← curry_natural_left, ← Category.assoc, hconst]

private def rawLift
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    {K : SSet.{u}} (c : K ⟶ C) (t : (Δ[2] : SSet.{u}) ⊗ K ⟶ M.total)
    (hb : productTriangleBottom ▷ K ≫ t = (Δ[1] : SSet.{u}) ◁ c ≫ transposedCylinder M H)
    (ha : productTriangleApex ▷ K ≫ t = fst _ _ ≫ d ≫ M.targetInclusion) :
    K ⟶ rawComma M H d :=
  pullback.lift (curry t) c (by
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [rawRestrictions, rawConstraints, Category.assoc, lift_fst, curry_pre_app,
        ← curry_natural_left] using congrArg curry hb
    · rw [Category.assoc, Category.assoc, rawRestrictions, rawConstraints, lift_snd, lift_snd,
        curry_pre_app, ← curry_natural_left, ← Category.assoc, whiskerLeft_fst, ha])

@[simp]
private theorem rawLift_parameter
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    {K : SSet.{u}} (c : K ⟶ C) (t : (Δ[2] : SSet.{u}) ⊗ K ⟶ M.total) (hb ha) :
    rawLift M H d c t hb ha ≫ rawCommaParameter M H d = c :=
  pullback.lift_snd _ _ _

@[simp]
private theorem rawLift_body
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    {K : SSet.{u}} (c : K ⟶ C) (t : (Δ[2] : SSet.{u}) ⊗ K ⟶ M.total) (hb ha) :
    rawBody M H d (rawLift M H d c t hb ha) = t := by
  rw [rawBody, rawLift, pullback.lift_fst, uncurry_curry]

private theorem rawBody_natural
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    {K L : SSet.{u}} (f : K ⟶ L) (k : L ⟶ rawComma M H d) :
    rawBody M H d (f ≫ k) = (Δ[2] : SSet.{u}) ◁ f ≫ rawBody M H d k := by
  rw [rawBody, rawBody, Category.assoc, uncurry_natural_left]

/-- Precomposing a probe pulls the literal triangle back in its parameter. -/
theorem rawCommaTriangle_naturality
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    {K L : SSet.{u}} (f : K ⟶ L) (k : L ⟶ rawComma M H d) :
    rawCommaTriangle M H d (f ≫ k) =
      (f ▷ (Δ[2] : SSet.{u})) ≫ rawCommaTriangle M H d k := by
  rw [rawCommaTriangle, rawBody_natural, rawCommaTriangle, ← Category.assoc,
    ← BraidedCategory.braiding_naturality_left, Category.assoc]

private theorem raw_hom_ext
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    {K : SSet.{u}} {k l : K ⟶ rawComma M H d}
    (hb : rawBody M H d k = rawBody M H d l)
    (hp : k ≫ rawCommaParameter M H d = l ≫ rawCommaParameter M H d) : k = l :=
  pullback.hom_ext (uncurry_injective hb) hp

/-- Probe data with the parameter in the first factor of the literal product. -/
structure RawCommaProbe
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D) (K : SSet.{u}) where
  parameter : K ⟶ C
  triangle : K ⊗ (Δ[2] : SSet.{u}) ⟶ M.total
  bottom_eq : (K ◁ productTriangleBottom) ≫ triangle = (parameter ▷ (Δ[1] : SSet.{u})) ≫ H.hom
  apex_eq : (K ◁ productTriangleApex) ≫ triangle = snd K (Δ[0] : SSet.{u}) ≫ d ≫ M.targetInclusion

private theorem swap_face {A B K : SSet.{u}} (f : A ⟶ B) :
    (β_ A K).hom ≫ (K ◁ f) = (f ▷ K) ≫ (β_ B K).hom :=
  (BraidedCategory.braiding_naturality_left f K).symm

/-- Every literal product triangle with the specified bottom and apex is represented, on
every parameter simplicial set. -/
def rawCommaHomEquiv
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    (K : SSet.{u}) : (K ⟶ rawComma M H d) ≃ RawCommaProbe M H d K where
  toFun k := ⟨k ≫ rawCommaParameter M H d, rawCommaTriangle M H d k, by
    rw [rawCommaTriangle, ← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc, rawBody_bottom,
      ← Category.assoc, ← BraidedCategory.braiding_naturality_left, Category.assoc,
      transposedCylinder, SymmetricCategory.symmetry_assoc], by
    rw [rawCommaTriangle, ← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc, rawBody_apex,
      braiding_hom_fst_assoc]⟩
  invFun p := rawLift M H d p.parameter ((β_ (Δ[2] : SSet.{u}) K).hom ≫ p.triangle) (by
    rw [← Category.assoc, ← swap_face, Category.assoc, p.bottom_eq, ← Category.assoc,
      ← BraidedCategory.braiding_naturality_right, Category.assoc]) (by
    rw [← Category.assoc, ← swap_face, Category.assoc, p.apex_eq, braiding_hom_snd_assoc])
  left_inv k := by
    apply raw_hom_ext M H d
    · dsimp only
      rw [rawLift_body, rawCommaTriangle, SymmetricCategory.symmetry_assoc]
    · exact rawLift_parameter M H d _ _ _ _
  right_inv p := by
    cases p
    simp [rawCommaTriangle, SymmetricCategory.symmetry_assoc]

@[simp]
theorem rawCommaHomEquiv_triangle
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    {K : SSet.{u}} (k : K ⟶ rawComma M H d) :
    (rawCommaHomEquiv M H d K k).triangle = rawCommaTriangle M H d k := by
  unfold rawCommaHomEquiv
  rfl

@[simp]
theorem rawCommaHomEquiv_parameter
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    {K : SSet.{u}} (k : K ⟶ rawComma M H d) :
    (rawCommaHomEquiv M H d K k).parameter = k ≫ rawCommaParameter M H d := by
  unfold rawCommaHomEquiv
  rfl

private abbrev face02 : (Δ[1] : SSet.{u}) ⟶ Δ[2] := stdSimplex.δ (1 : Fin 3)
private abbrev face12 : (Δ[1] : SSet.{u}) ⟶ Δ[2] := stdSimplex.δ (0 : Fin 3)
private abbrev vertex1 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
private abbrev vertex0 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
private abbrev point (K : SSet.{u}) := stdSimplex.isTerminalObj₀.from K

/-- The ordinal map `0, 1, 1` specifying the projection of the source triangle. -/
abbrev productTriangleProjection : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  stdSimplex.σ (1 : Fin 2)

private theorem projection_bottom : productTriangleBottom.{u} ≫ productTriangleProjection = 𝟙 _ := by
  decide

private theorem projection_02 : face02.{u} ≫ productTriangleProjection = 𝟙 _ := by
  decide

private theorem projection_12 : face12.{u} ≫ productTriangleProjection = point _ ≫ vertex1 := by
  apply yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

private theorem projection_apex : productTriangleApex.{u} ≫ productTriangleProjection = vertex1 := by
  decide

private theorem target_over : M.targetInclusion ≫ M.projection = point D ≫ vertex1 := by
  rw [targetInclusion, Category.assoc, pullback.condition]
  rw [← Category.assoc]
  exact (congrArg (· ≫ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
    (stdSimplex.isTerminalObj₀.hom_ext _ (point D))).trans
      (congrArg (point D ≫ ·) stdSimplex.δ_zero_eq_const.symm)

private theorem transposed_over
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) :
    transposedCylinder M H ≫ M.projection = fst (Δ[1] : SSet.{u}) C := by
  rw [transposedCylinder, Category.assoc, H.over, braiding_hom_snd]

private theorem triangle_hom_ext_over_interval {K : SSet.{u}}
    {f g : (Δ[2] : SSet.{u}) ⊗ K ⟶ Δ[1]}
    (hb : productTriangleBottom ▷ K ≫ f = productTriangleBottom ▷ K ≫ g)
    (ha : productTriangleApex ▷ K ≫ f = productTriangleApex ▷ K ≫ g) : f = g := by
  apply stdSimplex_hom_ext_on_vertices
  rintro ⟨x, y⟩
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases j
  · exact congrArg (fun h => h.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, y)) hb
  · exact congrArg (fun h => h.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, y)) hb
  · exact congrArg (fun h => h.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, y)) ha

private theorem rawBody_over
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    {K : SSet.{u}} (k : K ⟶ rawComma M H d) :
    rawBody M H d k ≫ M.projection = fst _ _ ≫ productTriangleProjection := by
  apply triangle_hom_ext_over_interval
  · rw [← Category.assoc, rawBody_bottom, Category.assoc, transposed_over, whiskerLeft_fst,
      whiskerRight_fst_assoc, projection_bottom, Category.comp_id]
  · rw [← Category.assoc, rawBody_apex, Category.assoc, Category.assoc, target_over,
      whiskerRight_fst_assoc, projection_apex]
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ vertex1) (stdSimplex.isTerminalObj₀.hom_ext _ _)

theorem rawCommaTriangle_over
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    {K : SSet.{u}} (k : K ⟶ rawComma M H d) :
    rawCommaTriangle M H d k ≫ M.projection = snd _ _ ≫ productTriangleProjection := by
  rw [rawCommaTriangle, Category.assoc, rawBody_over, braiding_hom_fst_assoc]

private theorem vertex_whisker {K : SSet.{u}} (i : Fin 2) :
    (if i = 0 then vertex0 else vertex1) ▷ K = snd (Δ[0] : SSet.{u}) K ≫ leftCylinderEndpoint i K := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerRight_fst, Category.assoc]
    fin_cases i <;> simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const,
      stdSimplex.δ_zero_eq_const, SSet.comp_const]
  · simp [leftCylinderEndpoint]

private theorem transposed_at
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (i : Fin 2) :
    leftCylinderEndpoint i C ≫ transposedCylinder M H =
      intervalFace C i ≫ H.hom := by
  rfl

private theorem faceEndpoint_eq {K : SSet.{u}} {X : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⊗ K ⟶ X) (i : Fin 2) {x : K ⟶ X}
    (h : (if i = 0 then vertex0 else vertex1) ▷ K ≫ e = snd (Δ[0] : SSet.{u}) K ≫ x) :
    curry e ≫ arrowEndpoint X i = x := by
  rw [curry_arrowEndpoint]
  rw [vertex_whisker, Category.assoc] at h
  have hh := congrArg (lift (point K) (𝟙 K) ≫ ·) h
  simpa only [← Category.assoc, lift_snd, Category.id_comp] using hh

private theorem rawSide_target
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    {K : SSet.{u}} (k : K ⟶ rawComma M H d) (j : Fin 2) :
    curry (stdSimplex.δ j.castSucc ▷ K ≫ rawBody M H d k) ≫ arrowEndpoint M.total 1 =
      point K ≫ d ≫ M.targetInclusion := by
  apply faceEndpoint_eq
  rw [ite_eq_right (by decide), ← Category.assoc, ← comp_whiskerRight]
  have h : vertex1.{u} ≫ stdSimplex.δ j.castSucc = productTriangleApex := by
    fin_cases j <;> decide
  rw [h, rawBody_apex]
  exact (congrArg (· ≫ d ≫ M.targetInclusion)
    (stdSimplex.isTerminalObj₀.hom_ext (fst Δ[0] K) (snd Δ[0] K ≫ point K))).trans
      (Category.assoc _ _ _)

private theorem rawSide_source
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    {K : SSet.{u}} (k : K ⟶ rawComma M H d) (j : Fin 2) :
    curry (stdSimplex.δ j.castSucc ▷ K ≫ rawBody M H d k) ≫ arrowEndpoint M.total 0 =
      k ≫ rawCommaParameter M H d ≫ (if j = 0 then F ≫ M.targetInclusion else M.sourceInclusion) := by
  apply faceEndpoint_eq
  rw [ite_eq_left rfl, ← Category.assoc, ← comp_whiskerRight]
  have h : vertex0.{u} ≫ stdSimplex.δ j.castSucc =
      (if j = 0 then vertex1 else vertex0) ≫ productTriangleBottom := by
    fin_cases j <;> decide
  rw [h, comp_whiskerRight, Category.assoc, rawBody_bottom, ← Category.assoc,
    ← whisker_exchange, Category.assoc]
  have h₁ := vertex_whisker (K := C) 1
  have h₀ := vertex_whisker (K := C) 0
  rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)] at h₁
  rw [ite_eq_left rfl] at h₀
  fin_cases j
  · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, ite_eq_left rfl, ite_eq_left rfl,
      h₁, Category.assoc, transposed_at, H.atTarget, whiskerLeft_snd_assoc, Category.assoc]
  · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl,
      ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      h₀, Category.assoc, transposed_at, H.atSource, whiskerLeft_snd_assoc, Category.assoc]

/-- The fixed-target arrow fiber equipped with its actual source evaluation. -/
abbrev fixedTargetSource {X : SSet.{u}} (d : Δ[0] ⟶ X) :
    fixedTargetArrowFiber d ⟶ X :=
  pullback.fst (arrowEndpoint X 1) d ≫ arrowEndpoint X 0

/-- The strict base change of the fixed-target arrow fiber in the correspondence. -/
abbrev rawMixedComma (d : Δ[0] ⟶ D) : SSet.{u} :=
  pullback (fixedTargetSource (d ≫ M.targetInclusion)) M.sourceInclusion

/-- The strict base change of the fixed-target arrow fiber in the original target. -/
abbrev rawRightComma (F : C ⟶ D) (d : Δ[0] ⟶ D) : SSet.{u} :=
  pullback (fixedTargetSource d) F

private def fixedTargetLift {X K : SSet.{u}} (d : Δ[0] ⟶ X)
    (e : (Δ[1] : SSet.{u}) ⊗ K ⟶ X)
    (he : curry e ≫ arrowEndpoint X 1 = point K ≫ d) :
    K ⟶ fixedTargetArrowFiber d :=
  pullback.lift (curry e) (point K) he

/-- Restriction to face 02 lands in the source change of base of the fixed-target arrow fiber. -/
def rawCommaToMixed
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D) :
    rawComma M H d ⟶ rawMixedComma M d :=
  pullback.lift
    (fixedTargetLift (d ≫ M.targetInclusion) (face02 ▷ _ ≫ rawBody M H d (𝟙 _))
      (rawSide_target M H d (𝟙 _) 1))
    (rawCommaParameter M H d) (by
      rw [fixedTargetLift, ← Category.assoc, pullback.lift_fst]
      have h := rawSide_source M H d (𝟙 _) 1
      rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), Category.id_comp] at h
      exact h)

private def rightSide {K : SSet.{u}} [IsIso M.target]
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    (k : K ⟶ rawComma M H d) : (Δ[1] : SSet.{u}) ⊗ K ⟶ D :=
  pullback.lift (face12 ▷ K ≫ rawBody M H d k) (point _) (by
    rw [Category.assoc, rawBody_over, whiskerRight_fst_assoc, projection_12, ← Category.assoc]
    change _ = point _ ≫ vertex1
    exact congrArg (· ≫ vertex1) (stdSimplex.isTerminalObj₀.hom_ext _ _)) ≫ inv M.target

@[reassoc]
private theorem rightSide_inclusion {K : SSet.{u}} [IsIso M.target]
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    (k : K ⟶ rawComma M H d) :
    rightSide M H d k ≫ M.targetInclusion = face12 ▷ K ≫ rawBody M H d k := by
  rw [rightSide, targetInclusion, Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]

private theorem target_mono [IsIso M.target] : Mono M.targetInclusion := by
  have : Mono (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) := stdSimplex.isTerminalObj₀.mono_from _
  change Mono (M.target ≫ pullback.fst M.projection _)
  infer_instance

private theorem rightSide_endpoint {K : SSet.{u}} [IsIso M.target]
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    (k : K ⟶ rawComma M H d) (i : Fin 2) :
    curry (rightSide M H d k) ≫ arrowEndpoint D i =
      if i = 0 then k ≫ rawCommaParameter M H d ≫ F else point K ≫ d := by
  let := target_mono M
  apply (cancel_mono M.targetInclusion).1
  rw [Category.assoc, ← arrowEndpoint_postcomp, ← Category.assoc, ← curry_natural_right,
    rightSide_inclusion]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · rw [ite_eq_left rfl, Category.assoc, Category.assoc]
    have h := rawSide_source M H d k 0
    rw [ite_eq_left rfl] at h
    exact h
  · rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), Category.assoc]
    exact rawSide_target M H d k 0

/-- Restriction to face 12 factors through the strict target and lies over the original functor. -/
def rawCommaToRight [IsIso M.target]
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D) :
    rawComma M H d ⟶ rawRightComma F d :=
  pullback.lift (fixedTargetLift d (rightSide M H d (𝟙 _)) (by
      have h := rightSide_endpoint M H d (𝟙 _) 1
      rwa [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)] at h))
    (rawCommaParameter M H d) (by
      rw [fixedTargetLift, ← Category.assoc, pullback.lift_fst]
      have h := rightSide_endpoint M H d (𝟙 _) 0
      rwa [ite_eq_left rfl, Category.id_comp] at h)

private abbrev sideFace (j : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[2] := stdSimplex.δ j.castSucc
private abbrev triangleHorn (j : Fin 2) := horn.{u} 2 j.rev.castSucc
private abbrev hornBottom (j : Fin 2) : (Δ[1] : SSet.{u}) ⟶ triangleHorn j :=
  horn.ι j.rev.castSucc 2 (by fin_cases j <;> decide)
private abbrev hornSide (j : Fin 2) : (Δ[1] : SSet.{u}) ⟶ triangleHorn j :=
  horn.ι j.rev.castSucc j.castSucc (by fin_cases j <;> decide)
private abbrev bottomVertex (j : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  if j = 0 then vertex1 else vertex0

private theorem horn_pushout (j : Fin 2) (K : SSet.{u}) :
    IsPushout (bottomVertex j ▷ K) (vertex0 ▷ K) (hornBottom j ▷ K) (hornSide j ▷ K) := by
  fin_cases j
  · exact horn₂₁.isPushout.map (tensorRight K)
  · exact horn₂₀.isPushout.map (tensorRight K)

private theorem side_apex (j : Fin 2) : vertex1.{u} ≫ sideFace j = productTriangleApex := by
  fin_cases j <;> decide

private theorem boundary_horn_lift
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion))
    [InnerFibration M.projection] (j : Fin 2) (n : ℕ)
    (hH : j = 1 → ∀ x : C _⦋0⦌, IsCocartesianEdge M.projection (intervalEdge x ≫ H.hom))
    {a : ((triangleHorn j).unionProd (boundary n) : SSet.{u}) ⟶ M.total}
    (sq : CommSq a ((triangleHorn j).unionProd (boundary n)).ι M.projection
      (fst (Δ[2] : SSet.{u}) Δ[n] ≫ productTriangleProjection))
    (c : (Δ[n] : SSet.{u}) ⟶ C)
    (hb : (hornBottom j ▷ (Δ[n] : SSet.{u})) ≫
      Subcomplex.unionProd.ι₂ (triangleHorn j) (boundary n) ≫ a =
      (Δ[1] : SSet.{u}) ◁ c ≫ transposedCylinder M H) :
    sq.HasLift := by
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
  rcases hj with rfl | rfl
  · exact (innerAnodyneExtensions_unionProd_ι' (triangleHorn 0) (boundary n)
      (innerAnodyneExtensions.horn_ι (by decide) (by decide)) _ (by rwa [← innerFibration_iff])).sq_hasLift sq
  · cases n with
    | zero =>
      let A := triangleHorn 1
      let B := boundary.{u} 0
      let v (T : SSet.{u}) : T ⟶ T ⊗ (Δ[0] : SSet.{u}) := lift (𝟙 T) (point T)
      have hnat {X Y : SSet.{u}} (f : X ⟶ Y) : v X ≫ (f ▷ Δ[0]) = f ≫ v Y := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [v]
        · simp only [Category.assoc, whiskerRight_snd, v, lift_snd]
          exact stdSimplex.isTerminalObj₀.hom_ext _ _
      let a' := v (A : SSet.{u}) ≫ Subcomplex.unionProd.ι₂ A B ≫ a
      let sq' : CommSq a' A.ι M.projection productTriangleProjection := ⟨by
        dsimp only [a']
        rw [Category.assoc, Category.assoc, sq.w, Subcomplex.unionProd.ι₂_ι_assoc,
          whiskerRight_fst_assoc, ← Category.assoc, lift_fst, Category.id_comp]⟩
      let x := c.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
      have he : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 0 = hornBottom 1 := by
        apply (cancel_mono A.ι).1
        change _ ≫ (horn.{u} (0 + 0 + 2) 0).ι = _
        rw [LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι]
        change _ = hornBottom 1 ≫ (horn.{u} 2 0).ι
        erw [horn.ι_ι]
        decide
      have hEdge : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge 0 ≫ a' =
          intervalEdge x ≫ H.hom := by
        dsimp only [a']
        rw [he, ← Category.assoc, ← hnat (hornBottom 1)]
        simp only [Category.assoc]
        rw [hb, transposedCylinder]
        simp only [← Category.assoc]
        apply congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ C ⊗ Δ[1] => f ≫ H.hom)
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, braiding_hom_fst, whiskerLeft_snd, v,
            intervalEdge, lift_fst, x]
          rw [show point (Δ[1] : SSet.{u}) = SSet.const (stdSimplex.obj₀Equiv.symm 0) from
            stdSimplex.isTerminalObj₀.hom_ext _ _, ← Category.assoc, lift_snd, SSet.const_comp]
        · simp [v, intervalEdge]
      obtain ⟨l⟩ :=
        ((HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).1 (hH rfl x) 0 sq' hEdge).exists_lift
      refine CommSq.HasLift.mk' ⟨fst _ _ ≫ l.l, ?_, by rw [Category.assoc, l.fac_right]⟩
      apply (Subcomplex.unionProd.isPushout A B).hom_ext
      · have hB : IsInitial (B : SSet.{u}) :=
          Subcomplex.isInitialBot.ofIso (Subcomplex.eqToIso boundary_zero.symm)
        exact (hB.isInitialObj (tensorLeft (Δ[2] : SSet.{u}))).hom_ext _ _
      · have hpoint : Epi (v (A : SSet.{u})) := by
          have hl : v (A : SSet.{u}) ≫ fst _ _ = 𝟙 _ := lift_fst _ _
          have hr : fst (A : SSet.{u}) Δ[0] ≫ v (A : SSet.{u}) = 𝟙 _ := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, hl, Category.comp_id, Category.id_comp]
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          let : IsIso (v (A : SSet.{u})) := ⟨fst _ _, hl, hr⟩
          infer_instance
        apply (cancel_epi (v (A : SSet.{u}))).1
        change v (A : SSet.{u}) ≫ Subcomplex.unionProd.ι₂ A B ≫ (A.unionProd B).ι ≫
          fst _ _ ≫ l.l = a'
        rw [Subcomplex.unionProd.ι₂_ι_assoc, whiskerRight_fst_assoc,
          ← Category.assoc, lift_fst, Category.id_comp]
        exact l.fac_left
    | succ n =>
      let z : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
        ⟨stdSimplex.obj₀Equiv.symm 0, by
          rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
          trivial⟩
      let e : (Δ[1] : SSet.{u}) ⟶ ((triangleHorn 1).unionProd (boundary (n + 1)) : SSet.{u}) :=
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
          (hornBottom 1 ▷ (Δ[n + 1] : SSet.{u})) ≫ Subcomplex.unionProd.ι₂ _ _
      have he : e = SSet.yonedaEquiv.symm
          (LeanFormalizations.Quasicategories.firstOuterHornPrismCorner 1 n) := by
        apply (cancel_mono ((triangleHorn 1).unionProd (boundary (n + 1))).ι).1
        change (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫
            (hornBottom 1 ▷ (Δ[n + 1] : SSet.{u})) ≫
              Subcomplex.unionProd.ι₂ (triangleHorn 1) (boundary (n + 1)) ≫
                ((triangleHorn 1).unionProd (boundary (n + 1))).ι = _
        rw [Subcomplex.unionProd.ι₂_ι]
        have h01 : hornBottom 1 ≫ (triangleHorn 1).ι = productTriangleBottom := horn.ι_ι _ _ _
        rw [← comp_whiskerRight, h01]
        apply SSet.yonedaEquiv.injective
        let z' := LeanFormalizations.Quasicategories.firstOuterHornPrismCorner.{u} 1 n
        calc
          _ = z'.val := by
            rw [SSet.yonedaEquiv_comp]
            change _ = (LeanFormalizations.Quasicategories.firstOuterHornPrismCorner.{u} 1 n).val
            rw [LeanFormalizations.Quasicategories.firstOuterHornPrismCorner_val]
            apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
          _ = _ := by
            let ι := ((horn.{u} (1 + 1) 0).unionProd (boundary (n + 1))).ι
            exact (Equiv.apply_symm_apply SSet.yonedaEquiv (ι.app _ z')).symm.trans
              (congrArg SSet.yonedaEquiv (SSet.yonedaEquiv_symm_comp z' ι).symm)
      have hc : e ≫ a = intervalEdge (c.app _ z.val) ≫ H.hom := by
        dsimp only [e]
        simp only [Category.assoc]
        rw [hb, transposedCylinder]
        simp only [← Category.assoc]
        apply congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ C ⊗ Δ[1] => f ≫ H.hom)
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.const_comp, z]
        · simp
      apply LeanFormalizations.Quasicategories.hasLift_firstOuterHornPrism_of_corner_lifts _ 1 n sq
      intro m f g cell h
      apply (HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).1 (hH rfl _) m cell
      rw [h, ← SSet.yonedaEquiv_symm_comp, ← he, hc]

private abbrev attachingBoundary (n : ℕ) : (∂Δ[n] : SSet.{u}) ⟶ Δ[n] := (boundary n).ι

private theorem rawBody_extension
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    [InnerFibration M.projection] (j : Fin 2) (n : ℕ)
    (hH : j = 1 → ∀ x : C _⦋0⦌, IsCocartesianEdge M.projection (intervalEdge x ≫ H.hom))
    (k : (∂Δ[n] : SSet.{u}) ⟶ rawComma M H d)
    (c : (Δ[n] : SSet.{u}) ⟶ C) (hc : attachingBoundary n ≫ c = k ≫ rawCommaParameter M H d)
    (v : (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ M.total)
    (hglue : bottomVertex j ▷ (Δ[n] : SSet.{u}) ≫
       (Δ[1] : SSet.{u}) ◁ c ≫ transposedCylinder M H = vertex0 ▷ (Δ[n] : SSet.{u}) ≫ v)
    (htarget : vertex1 ▷ (Δ[n] : SSet.{u}) ≫ v = fst _ _ ≫ d ≫ M.targetInclusion)
    (hboundary : (Δ[1] : SSet.{u}) ◁ attachingBoundary n ≫ v =
      sideFace j ▷ (∂Δ[n] : SSet.{u}) ≫ rawBody M H d k)
    (hover : v ≫ M.projection = fst _ _ ≫ sideFace j ≫ productTriangleProjection) :
    ∃ l : (Δ[n] : SSet.{u}) ⟶ rawComma M H d, attachingBoundary n ≫ l = k ∧
      l ≫ rawCommaParameter M H d = c ∧ sideFace j ▷ (Δ[n] : SSet.{u}) ≫ rawBody M H d l = v := by
  let K := (∂Δ[n] : SSet.{u})
  let L := (Δ[n] : SSet.{u})
  let i := attachingBoundary n
  let A := triangleHorn j
  let U := A.unionProd (boundary n)
  let G := (Δ[1] : SSet.{u}) ◁ c ≫ transposedCylinder M H
  let S := horn_pushout j L
  let g := S.desc G v hglue
  have bg : hornBottom j ▷ L ≫ g = G := S.inl_desc _ _ _
  have sg : hornSide j ▷ L ≫ g = v := S.inr_desc _ _ _
  have hcompat : A.ι ▷ K ≫ rawBody M H d k = (A : SSet.{u}) ◁ i ≫ g := by
    apply (horn_pushout j K).hom_ext
    · rw [← comp_whiskerRight_assoc, horn.ι_ι, rawBody_bottom]
      symm
      rw [← Category.assoc, ← whisker_exchange, Category.assoc, bg]
      change (Δ[1] : SSet.{u}) ◁ i ≫ (Δ[1] : SSet.{u}) ◁ c ≫ _ = _
      rw [← whiskerLeft_comp_assoc, hc]
    · rw [← comp_whiskerRight_assoc, horn.ι_ι, ← Category.assoc, ← whisker_exchange,
        Category.assoc, sg, hboundary]
  let P := Subcomplex.unionProd.isPushout A (boundary n)
  let a := P.desc (rawBody M H d k) g hcompat
  have fa : Subcomplex.unionProd.ι₁ A (boundary n) ≫ a = rawBody M H d k := P.inl_desc _ _ _
  have sa : Subcomplex.unionProd.ι₂ A (boundary n) ≫ a = g := P.inr_desc _ _ _
  have hg : g ≫ M.projection = A.ι ▷ L ≫ fst _ _ ≫ productTriangleProjection := by
    apply S.hom_ext
    · rw [← Category.assoc, bg, ← comp_whiskerRight_assoc, horn.ι_ι, whiskerRight_fst_assoc,
        projection_bottom, Category.comp_id, Category.assoc, transposed_over, whiskerLeft_fst]
    · rw [← Category.assoc, sg, hover, ← comp_whiskerRight_assoc, horn.ι_ι, whiskerRight_fst_assoc]
  let sq : CommSq a U.ι M.projection (fst _ _ ≫ productTriangleProjection) := ⟨by
    apply P.hom_ext
    · rw [← Category.assoc, fa, rawBody_over, Subcomplex.unionProd.ι₁_ι_assoc, whiskerLeft_fst_assoc]
    · rw [← Category.assoc, sa, hg, Subcomplex.unionProd.ι₂_ι_assoc]⟩
  have hBottom : hornBottom j ▷ L ≫ Subcomplex.unionProd.ι₂ A (boundary n) ≫ a = G := by
    rw [sa, bg]
  obtain ⟨f⟩ := (boundary_horn_lift M H j n hH sq c hBottom).exists_lift
  have hB : (Δ[2] : SSet.{u}) ◁ i ≫ f.l = rawBody M H d k := by
    rw [← Subcomplex.unionProd.ι₁_ι_assoc, f.fac_left, fa]
  have hHorn : A.ι ▷ L ≫ f.l = g := by
    rw [← Subcomplex.unionProd.ι₂_ι_assoc, f.fac_left, sa]
  have hBottom' : productTriangleBottom ▷ L ≫ f.l = G := by
    rw [show productTriangleBottom = hornBottom j ≫ A.ι from (horn.ι_ι _ _ _).symm,
      comp_whiskerRight_assoc, hHorn, bg]
  have hSide : sideFace j ▷ L ≫ f.l = v := by
    rw [show sideFace j = hornSide j ≫ A.ι from (horn.ι_ι _ _ _).symm,
      comp_whiskerRight_assoc, hHorn, sg]
  have hApex : productTriangleApex ▷ L ≫ f.l = fst _ _ ≫ d ≫ M.targetInclusion := by
    rw [← side_apex j, comp_whiskerRight_assoc, hSide, htarget]
  let l := rawLift M H d c f.l hBottom' hApex
  refine ⟨l, raw_hom_ext M H d ?_ ?_, rawLift_parameter M H d _ _ _ _, ?_⟩
  · rw [rawBody_natural, rawLift_body, hB]
  · rw [Category.assoc, rawLift_parameter, hc]
  · rw [rawLift_body, hSide]

private abbrev fixedArrow {X : SSet.{u}} (d : Δ[0] ⟶ X) :=
  pullback.fst (arrowEndpoint X 1) d

private abbrev fixedBody {X K : SSet.{u}} (d : Δ[0] ⟶ X) (k : K ⟶ fixedTargetArrowFiber d) :
    (Δ[1] : SSet.{u}) ⊗ K ⟶ X :=
  uncurry (k ≫ fixedArrow d)

private theorem fixed_hom_ext {X K : SSet.{u}} (d : Δ[0] ⟶ X)
    {k l : K ⟶ fixedTargetArrowFiber d} (h : fixedBody d k = fixedBody d l) : k = l :=
  pullback.hom_ext (uncurry_injective h) (stdSimplex.isTerminalObj₀.hom_ext _ _)

@[reassoc]
theorem rawCommaToMixed_parameter
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D) :
    rawCommaToMixed M H d ≫ pullback.snd _ _ = rawCommaParameter M H d :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem rawCommaToRight_parameter [IsIso M.target]
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D) :
    rawCommaToRight M H d ≫ pullback.snd _ _ = rawCommaParameter M H d :=
  pullback.lift_snd _ _ _

private theorem mixed_body
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    {K : SSet.{u}} (k : K ⟶ rawComma M H d) :
    fixedBody (d ≫ M.targetInclusion) (k ≫ rawCommaToMixed M H d ≫ pullback.fst _ _) =
      face02 ▷ K ≫ rawBody M H d k := by
  change uncurry ((k ≫ rawCommaToMixed M H d ≫ pullback.fst _ _) ≫ fixedArrow _) = _
  simp only [rawCommaToMixed, fixedTargetLift, Category.assoc, pullback.lift_fst, uncurry_natural_left,
    uncurry_curry]
  rw [whisker_exchange_assoc, ← rawBody_natural, Category.comp_id]

private theorem right_body [IsIso M.target]
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    {K : SSet.{u}} (k : K ⟶ rawComma M H d) :
    fixedBody d (k ≫ rawCommaToRight M H d ≫ pullback.fst _ _) ≫ M.targetInclusion =
      face12 ▷ K ≫ rawBody M H d k := by
  change uncurry ((k ≫ rawCommaToRight M H d ≫ pullback.fst _ _) ≫ fixedArrow _) ≫ _ = _
  simp only [rawCommaToRight, fixedTargetLift, Category.assoc, pullback.lift_fst, uncurry_natural_left,
    uncurry_curry, rightSide_inclusion]
  rw [whisker_exchange_assoc, ← rawBody_natural, Category.comp_id]

/-- On every probe, the arrow in the mixed fixed-target fiber is the literal 02 edge. -/
theorem rawCommaToMixed_face
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    {K : SSet.{u}} (k : K ⟶ rawComma M H d) :
    (β_ K (Δ[1] : SSet.{u})).hom ≫
        uncurry (k ≫ rawCommaToMixed M H d ≫ pullback.fst _ _ ≫
          pullback.fst (arrowEndpoint M.total 1) (d ≫ M.targetInclusion)) =
      (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ rawCommaTriangle M H d k := by
  simp only [rawCommaTriangle]
  rw [BraidedCategory.braiding_naturality_right_assoc, ← mixed_body M H d k]
  rfl

/-- On every probe, the arrow in the original target fiber gives the literal 12 edge
after inclusion into the correspondence. -/
theorem rawCommaToRight_face [IsIso M.target]
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    {K : SSet.{u}} (k : K ⟶ rawComma M H d) :
    (β_ K (Δ[1] : SSet.{u})).hom ≫
        uncurry (k ≫ rawCommaToRight M H d ≫ pullback.fst _ _ ≫
          pullback.fst (arrowEndpoint D 1) d) ≫ M.targetInclusion =
      (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ rawCommaTriangle M H d k := by
  simp only [rawCommaTriangle]
  rw [BraidedCategory.braiding_naturality_right_assoc, ← right_body M H d k]
  rfl

private theorem fixedBody_target {X K : SSet.{u}} (d : Δ[0] ⟶ X) (f : K ⟶ fixedTargetArrowFiber d) :
    vertex1 ▷ K ≫ fixedBody d f = fst _ _ ≫ d := by
  have h := vertex_whisker (K := K) 1
  rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)] at h
  rw [h, Category.assoc, ← curry_arrowEndpoint, curry_uncurry, Category.assoc, pullback.condition]
  simp only [← Category.assoc]
  exact congrArg (· ≫ d) (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem fixedBody_source {X K : SSet.{u}} (d : Δ[0] ⟶ X) (f : K ⟶ fixedTargetArrowFiber d) :
    vertex0 ▷ K ≫ fixedBody d f = snd Δ[0] K ≫ f ≫ fixedTargetSource d := by
  rw [show vertex0 ▷ K = snd Δ[0] K ≫ leftCylinderEndpoint 0 K from vertex_whisker 0,
    Category.assoc, ← curry_arrowEndpoint, curry_uncurry, Category.assoc]

private theorem transposed_bottom_vertex
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion))
    {K : SSet.{u}} (c : K ⟶ C) (j : Fin 2) :
    bottomVertex j ▷ K ≫ (Δ[1] : SSet.{u}) ◁ c ≫ transposedCylinder M H =
      snd Δ[0] K ≫ c ≫ (if j = 0 then F ≫ M.targetInclusion else M.sourceInclusion) := by
  have h₁ := vertex_whisker (K := C) 1
  have h₀ := vertex_whisker (K := C) 0
  rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)] at h₁
  rw [ite_eq_left rfl] at h₀
  rw [← Category.assoc, ← whisker_exchange, Category.assoc]
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
  rcases hj with rfl | rfl
  · change _ ◁ c ≫ (vertex1 ▷ C) ≫ _ = _
    rw [h₁, Category.assoc, whiskerLeft_snd_assoc, transposed_at, H.atTarget, ite_eq_left rfl]
  · change _ ◁ c ≫ (vertex0 ▷ C) ≫ _ = _
    rw [h₀, Category.assoc, whiskerLeft_snd_assoc, transposed_at, H.atSource,
      ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]

private theorem over_of_edge_vertices {K : SSet.{u}} {f g : (Δ[1] : SSet.{u}) ⊗ K ⟶ Δ[1]}
    (h₀ : vertex0 ▷ K ≫ f = vertex0 ▷ K ≫ g)
    (h₁ : vertex1 ▷ K ≫ f = vertex1 ▷ K ≫ g) : f = g := by
  apply stdSimplex_hom_ext_on_vertices
  rintro ⟨x, y⟩
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases j
  · exact congrArg (fun h => h.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, y)) h₀
  · exact congrArg (fun h => h.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, y)) h₁

/-- The interval projection of a quasicategory is an inner fibration. -/
theorem innerFibration_projection [M.total.Quasicategory] : InnerFibration M.projection :=
  (innerFibration_iff_quasicategory_of_iso_nerve (stdSimplex.isoNerve.{u} 1) M.projection).2
    inferInstance

/-- The 02 restriction of all literal product triangles is a trivial Kan fibration. -/
theorem trivialKanFibrations_rawCommaToMixed [M.total.Quasicategory]
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    (hH : ∀ x : C _⦋0⦌, IsCocartesianEdge M.projection (intervalEdge x ≫ H.hom)) :
    trivialKanFibrations (rawCommaToMixed M H d) := by
  rw [trivialKanFibrations_iff]
  intro n
  constructor
  intro k b sq
  let : InnerFibration M.projection := innerFibration_projection M
  let c := b ≫ pullback.snd (fixedTargetSource (d ≫ M.targetInclusion)) M.sourceInclusion
  let v := fixedBody (d ≫ M.targetInclusion) (b ≫ pullback.fst _ _)
  have hc : attachingBoundary n ≫ c = k ≫ rawCommaParameter M H d := by
    calc
      attachingBoundary n ≫ c = (attachingBoundary n ≫ b) ≫ pullback.snd _ _ :=
        (Category.assoc _ _ _).symm
      _ = (k ≫ rawCommaToMixed M H d) ≫ pullback.snd _ _ :=
        congrArg (fun f => f ≫ pullback.snd (fixedTargetSource (d ≫ M.targetInclusion))
          M.sourceInclusion) sq.w.symm
      _ = _ := by rw [Category.assoc, rawCommaToMixed_parameter]
  have hv₀ : vertex0 ▷ (Δ[n] : SSet.{u}) ≫ v = snd Δ[0] Δ[n] ≫ c ≫ M.sourceInclusion := by
    rw [fixedBody_source, Category.assoc, pullback.condition]
    rfl
  have hv₁ : vertex1 ▷ (Δ[n] : SSet.{u}) ≫ v = fst _ _ ≫ d ≫ M.targetInclusion :=
    fixedBody_target _ _
  have hvb : (Δ[1] : SSet.{u}) ◁ attachingBoundary n ≫ v =
      face02 ▷ (∂Δ[n] : SSet.{u}) ≫ rawBody M H d k := by
    dsimp only [v, fixedBody]
    rw [← uncurry_natural_left]
    simp only [← Category.assoc]
    rw [← sq.w]
    simpa only [fixedBody, Category.assoc] using mixed_body M H d k
  have hvOver : v ≫ M.projection = fst _ _ ≫ face02 ≫ productTriangleProjection := by
    rw [projection_02, Category.comp_id]
    apply over_of_edge_vertices
    · rw [← Category.assoc, hv₀, whiskerRight_fst]
      have h : M.sourceInclusion ≫ M.projection = point C ≫ vertex0 := by
        rw [sourceInclusion, Category.assoc, pullback.condition, ← Category.assoc]
        exact (congrArg (· ≫ SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
          (stdSimplex.isTerminalObj₀.hom_ext _ (point C))).trans
            (congrArg (point C ≫ ·) stdSimplex.δ_one_eq_const.symm)
      simp only [Category.assoc, h]
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ vertex0) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rw [← Category.assoc, hv₁, Category.assoc, Category.assoc, target_over,
        whiskerRight_fst]
      simp only [← Category.assoc]
      exact congrArg (· ≫ vertex1) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hGlue := transposed_bottom_vertex M H c 1
  rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), ← hv₀] at hGlue
  obtain ⟨l, hl, hp, he⟩ :=
    rawBody_extension M H d 1 n (fun _ => hH) k c hc v hGlue hv₁ hvb hvOver
  refine CommSq.HasLift.mk' ⟨l, hl, pullback.hom_ext ?_ ?_⟩
  · apply fixed_hom_ext (d ≫ M.targetInclusion)
    rw [Category.assoc, mixed_body]
    exact he
  · rw [Category.assoc, rawCommaToMixed_parameter, hp]

/-- The 12 restriction of all literal product triangles is a trivial Kan fibration. -/
theorem trivialKanFibrations_rawCommaToRight [IsIso M.target] [M.total.Quasicategory]
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D) :
    trivialKanFibrations (rawCommaToRight M H d) := by
  rw [trivialKanFibrations_iff]
  intro n
  constructor
  intro k b sq
  let : InnerFibration M.projection := innerFibration_projection M
  let c := b ≫ pullback.snd (fixedTargetSource d) F
  let v := fixedBody d (b ≫ pullback.fst _ _) ≫ M.targetInclusion
  have hc : attachingBoundary n ≫ c = k ≫ rawCommaParameter M H d := by
    rw [← rawCommaToRight_parameter M H d, ← Category.assoc, ← Category.assoc, sq.w]
  have hv₀ : vertex0 ▷ (Δ[n] : SSet.{u}) ≫ v = snd Δ[0] Δ[n] ≫ c ≫ F ≫ M.targetInclusion := by
    dsimp only [v]
    rw [← Category.assoc, fixedBody_source]
    change snd Δ[0] Δ[n] ≫ (b ≫ pullback.fst (fixedTargetSource d) F) ≫
      fixedTargetSource d ≫ M.targetInclusion = _
    rw [Category.assoc, pullback.condition_assoc]
    rfl
  have hv₁ : vertex1 ▷ (Δ[n] : SSet.{u}) ≫ v = fst _ _ ≫ d ≫ M.targetInclusion := by
    dsimp only [v]
    rw [← Category.assoc, fixedBody_target, Category.assoc]
  have hvb : (Δ[1] : SSet.{u}) ◁ attachingBoundary n ≫ v =
      face12 ▷ (∂Δ[n] : SSet.{u}) ≫ rawBody M H d k := by
    dsimp only [v, fixedBody]
    rw [← Category.assoc, ← uncurry_natural_left]
    simp only [← Category.assoc]
    rw [← sq.w]
    simpa only [fixedBody, Category.assoc] using right_body M H d k
  have hvOver : v ≫ M.projection = fst _ _ ≫ face12 ≫ productTriangleProjection := by
    dsimp only [v]
    rw [Category.assoc, target_over, projection_12, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ vertex1) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hGlue := transposed_bottom_vertex M H c 0
  rw [ite_eq_left rfl, ← hv₀] at hGlue
  obtain ⟨l, hl, hp, he⟩ :=
    rawBody_extension M H d 0 n (fun h => False.elim ((by decide : (0 : Fin 2) ≠ 1) h))
      k c hc v hGlue hv₁ hvb hvOver
  refine CommSq.HasLift.mk' ⟨l, hl, pullback.hom_ext ?_ ?_⟩
  · apply fixed_hom_ext d
    let := target_mono M
    apply (cancel_mono M.targetInclusion).1
    rw [Category.assoc, right_body]
    exact he
  · rw [Category.assoc, rawCommaToRight_parameter, hp]

end

end HigherToposTheory.IntervalCorrespondence
