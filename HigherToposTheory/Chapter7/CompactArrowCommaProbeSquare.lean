module

public import HigherToposTheory.Chapter7.CompactArrowCommaProbeArrowFamily
import all HigherToposTheory.Chapter7.CompactArrowCommaProbeComparison
import all HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter5.AdjointFunctorCategories.ParametricOuterTriangle

/-!
# Relative transport squares for compact comma arrows

The retained triangles can be extended relative to parameter
monomorphisms from either of the vertical arrows.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v

namespace HigherToposTheory

noncomputable section


/-- Two triangles with an identified long side, displaying transport
between arrows along the prescribed source and target cylinders. -/
structure ProbeTransportTriangles {K E B : SSet.{v}} (p : E ⟶ B)
    (P : K ⊗ (Δ[1] : SSet.{v}) ⟶ B) (s t : K ⊗ (Δ[1] : SSet.{v}) ⟶ E) where
  first : K ⊗ (Δ[2] : SSet.{v}) ⟶ E
  second : K ⊗ (Δ[2] : SSet.{v}) ⟶ E
  first_base : first ≫ p = K ◁ stdSimplex.σ (0 : Fin 2) ≫ P
  second_base : second ≫ p = K ◁ stdSimplex.σ (1 : Fin 2) ≫ P
  target_face : K ◁ stdSimplex.δ (0 : Fin 3) ≫ first = t
  source_face : K ◁ stdSimplex.δ (2 : Fin 3) ≫ second = s
  diagonal : K ◁ stdSimplex.δ (1 : Fin 3) ≫ first = K ◁ stdSimplex.δ (1 : Fin 3) ≫ second

/-- Extend the two transport triangles relative to a parameter monomorphism,
with the initial arrow prescribed. -/
theorem exists_relativeProbeSquareLift_initial
    {A K E B : SSet.{v}} {p : E ⟶ B} [InnerFibration p]
    (hq : IsCocartesianFibration p) (i : A ⟶ K) [Mono i]
    (P : K ⊗ (Δ[1] : SSet.{v}) ⟶ B) (s t a : K ⊗ (Δ[1] : SSet.{v}) ⟶ E)
    (hs : s ≫ p = P) (ht : t ≫ p = P)
    (ha : a ≫ p = fst K (Δ[1] : SSet.{v}) ≫ SSet.ι₀ ≫ P)
    (hs₀ : SSet.ι₀ ≫ s = SSet.ι₀ ≫ a) (ht₀ : SSet.ι₁ ≫ a = SSet.ι₀ ≫ t)
    (hC : ∀ x : K _⦋0⦌, IsCocartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ s))
    (S : ProbeTransportTriangles p ((i ▷ (Δ[1] : SSet.{v})) ≫ P) ((i ▷ (Δ[1] : SSet.{v})) ≫ s) ((i ▷ (Δ[1] : SSet.{v})) ≫ t))
    (hSa : A ◁ stdSimplex.δ (2 : Fin 3) ≫ S.first = (i ▷ (Δ[1] : SSet.{v})) ≫ a) :
    ∃ M : ProbeTransportTriangles p P s t, K ◁ stdSimplex.δ (2 : Fin 3) ≫ M.first = a ∧
      (i ▷ (Δ[2] : SSet.{v})) ≫ M.first = S.first ∧ (i ▷ (Δ[2] : SSet.{v})) ≫ M.second = S.second := by
  let P₀ := K ◁ stdSimplex.σ (0 : Fin 2) ≫ P
  let P₁ := K ◁ stdSimplex.σ (1 : Fin 2) ≫ P
  have hJoin : K ◁ stdSimplex.δ (0 : Fin 2) ≫ a = K ◁ stdSimplex.δ (1 : Fin 2) ≫ t := by
    rw [probeFace_one, probeFace_zero, Category.assoc, Category.assoc, ht₀]
  have hA : a ≫ p = K ◁ stdSimplex.δ (2 : Fin 3) ≫ P₀ := by
    dsimp only [P₀]
    rw [ha, ← Category.assoc (K ◁ stdSimplex.δ (2 : Fin 3)), ← whiskerLeft_comp,
      probeTriangle_repeat_source, whiskerLeft_comp, Category.assoc,
      probeFace_zero, Category.assoc, whiskerLeft_fst_assoc]
  have hT : t ≫ p = K ◁ stdSimplex.δ (0 : Fin 3) ≫ P₀ := by
    dsimp only [P₀]
    rw [ht, ← Category.assoc, ← whiskerLeft_comp, probeTriangle_composition_faces.1,
      whiskerLeft_id, Category.id_comp]
  have hSU : S.first ≫ p = (i ▷ (Δ[2] : SSet.{v})) ≫ P₀ := by
    dsimp only [P₀]
    rw [S.first_base, MonoidalCategory.whisker_exchange_assoc]
  obtain ⟨U, hU, hU₂, hU₀, hUi⟩ :=
    exists_relativeProbeInnerTriangle i a t P₀ S.first hJoin hA hT hSU hSa S.target_face
  let b := K ◁ stdSimplex.δ (1 : Fin 3) ≫ U
  have hB : b ≫ p = K ◁ stdSimplex.δ (1 : Fin 3) ≫ P₁ := by
    rw [Category.assoc, hU]
    simp only [P₀, P₁, ← Category.assoc, ← whiskerLeft_comp, probeTriangle_composition_faces.2.2]
  have hStart : K ◁ stdSimplex.δ (1 : Fin 2) ≫ s = K ◁ stdSimplex.δ (1 : Fin 2) ≫ b := by
    dsimp only [b]
    rw [← Category.assoc, ← whiskerLeft_comp, probeTriangle_share_source, whiskerLeft_comp,
      Category.assoc, hU₂, probeFace_zero, Category.assoc, Category.assoc, hs₀]
  have hS : s ≫ p = K ◁ stdSimplex.δ (2 : Fin 3) ≫ P₁ := by
    dsimp only [P₁]
    rw [hs, ← Category.assoc, ← whiskerLeft_comp, probeTriangle_composition_faces.2.1,
      whiskerLeft_id, Category.id_comp]
  have hSV : S.second ≫ p = (i ▷ (Δ[2] : SSet.{v})) ≫ P₁ := by
    dsimp only [P₁]
    rw [S.second_base, MonoidalCategory.whisker_exchange_assoc]
  have hSb : A ◁ stdSimplex.δ (1 : Fin 3) ≫ S.second = (i ▷ (Δ[1] : SSet.{v})) ≫ b := by
    dsimp only [b]
    rw [← S.diagonal, ← Category.assoc, ← MonoidalCategory.whisker_exchange, Category.assoc, hUi]
  obtain ⟨V, hV, hV₂, hV₁, hVi⟩ :=
    AdjointFunctorCategories.fillRelativeFirstOuterTriangle i hq s b P₁ S.second
      hC hStart hS hB hSV S.source_face hSb
  exact ⟨⟨U, V, hU, hV, hU₀, hV₂, hV₁.symm⟩, hU₂, hUi, hVi⟩

/-- Extend the same pair relative to a parameter monomorphism, with
the terminal arrow prescribed. -/
theorem exists_relativeProbeSquareLift_terminal
    {A K E B : SSet.{v}} {p : E ⟶ B} (hp : IsCartesianFibration p)
    (i : A ⟶ K) [Mono i] (P : K ⊗ (Δ[1] : SSet.{v}) ⟶ B) (s t m : K ⊗ (Δ[1] : SSet.{v}) ⟶ E)
    (hs : s ≫ p = P) (ht : t ≫ p = P)
    (hm : m ≫ p = fst K (Δ[1] : SSet.{v}) ≫ SSet.ι₁ ≫ P)
    (hs₁ : SSet.ι₁ ≫ s = SSet.ι₀ ≫ m) (ht₁ : SSet.ι₁ ≫ m = SSet.ι₁ ≫ t)
    (hC : ∀ x : K _⦋0⦌, IsCartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ t))
    (S : ProbeTransportTriangles p ((i ▷ (Δ[1] : SSet.{v})) ≫ P) ((i ▷ (Δ[1] : SSet.{v})) ≫ s) ((i ▷ (Δ[1] : SSet.{v})) ≫ t))
    (hSm : A ◁ stdSimplex.δ (0 : Fin 3) ≫ S.second = (i ▷ (Δ[1] : SSet.{v})) ≫ m) :
    ∃ M : ProbeTransportTriangles p P s t, K ◁ stdSimplex.δ (0 : Fin 3) ≫ M.second = m ∧
      (i ▷ (Δ[2] : SSet.{v})) ≫ M.first = S.first ∧ (i ▷ (Δ[2] : SSet.{v})) ≫ M.second = S.second := by
  let : InnerFibration p := hp.innerFibration
  let P₀ := K ◁ stdSimplex.σ (0 : Fin 2) ≫ P
  let P₁ := K ◁ stdSimplex.σ (1 : Fin 2) ≫ P
  have hJoin : K ◁ stdSimplex.δ (0 : Fin 2) ≫ s = K ◁ stdSimplex.δ (1 : Fin 2) ≫ m := by
    rw [probeFace_one, probeFace_zero, Category.assoc, Category.assoc, hs₁]
  have hM : m ≫ p = K ◁ stdSimplex.δ (0 : Fin 3) ≫ P₁ := by
    dsimp only [P₁]
    rw [hm, ← Category.assoc (K ◁ stdSimplex.δ (0 : Fin 3)), ← whiskerLeft_comp,
      probeTriangle_repeat_target, whiskerLeft_comp, Category.assoc,
      probeFace_one, Category.assoc, whiskerLeft_fst_assoc]
  have hS : s ≫ p = K ◁ stdSimplex.δ (2 : Fin 3) ≫ P₁ := by
    dsimp only [P₁]
    rw [hs, ← Category.assoc, ← whiskerLeft_comp, probeTriangle_composition_faces.2.1,
      whiskerLeft_id, Category.id_comp]
  have hSV : S.second ≫ p = (i ▷ (Δ[2] : SSet.{v})) ≫ P₁ := by
    dsimp only [P₁]
    rw [S.second_base, MonoidalCategory.whisker_exchange_assoc]
  obtain ⟨V, hV, hV₂, hV₀, hVi⟩ :=
    exists_relativeProbeInnerTriangle i s m P₁ S.second hJoin hS hM hSV S.source_face hSm
  let b := K ◁ stdSimplex.δ (1 : Fin 3) ≫ V
  have hB : b ≫ p = K ◁ stdSimplex.δ (1 : Fin 3) ≫ P₀ := by
    rw [Category.assoc, hV]
    simp only [P₀, P₁, ← Category.assoc, ← whiskerLeft_comp, probeTriangle_composition_faces.2.2]
  have hEnd : K ◁ stdSimplex.δ (0 : Fin 2) ≫ b = K ◁ stdSimplex.δ (0 : Fin 2) ≫ t := by
    dsimp only [b]
    rw [probeFace_one, Category.assoc, Category.assoc, ← Category.assoc SSet.ι₁,
      ← probeVertex_two, Category.assoc, hV₀, ht₁]
  have hT : t ≫ p = K ◁ stdSimplex.δ (0 : Fin 3) ≫ P₀ := by
    dsimp only [P₀]
    rw [ht, ← Category.assoc, ← whiskerLeft_comp, probeTriangle_composition_faces.1,
      whiskerLeft_id, Category.id_comp]
  have hSU : S.first ≫ p = (i ▷ (Δ[2] : SSet.{v})) ≫ P₀ := by
    dsimp only [P₀]
    rw [S.first_base, MonoidalCategory.whisker_exchange_assoc]
  have hSb : A ◁ stdSimplex.δ (1 : Fin 3) ≫ S.first = (i ▷ (Δ[1] : SSet.{v})) ≫ b := by
    dsimp only [b]
    rw [S.diagonal, ← Category.assoc, ← MonoidalCategory.whisker_exchange, Category.assoc, hVi]
  obtain ⟨U, hU, hU₁, hU₀, hUi⟩ :=
    exists_relativeProbeLastOuterTriangle hp i b t P₀ S.first hC hEnd hB hT hSU hSb S.target_face
  exact ⟨⟨U, V, hU, hV, hU₀, hV₂, hU₁⟩, hV₀, hUi, hVi⟩

/-- The four sides of the original time-by-arrow square. -/
private theorem probeTransportSquareBoundary :
    let I := (Δ[1] : SSet.{v})
    let c₀ := stdSimplex.isTerminalObj₀.from I ≫ stdSimplex.δ (1 : Fin 2)
    let c₁ := stdSimplex.isTerminalObj₀.from I ≫ stdSimplex.δ (0 : Fin 2)
    stdSimplex.δ (2 : Fin 3) ≫ prismSimplex (m := 1) 0 = lift c₀ (𝟙 I) ∧
    stdSimplex.δ (0 : Fin 3) ≫ prismSimplex (m := 1) 0 = lift (𝟙 I) c₁ ∧
    stdSimplex.δ (2 : Fin 3) ≫ prismSimplex (m := 1) 1 = lift (𝟙 I) c₀ ∧
    stdSimplex.δ (0 : Fin 3) ≫ prismSimplex (m := 1) 1 = lift c₁ (𝟙 I) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply SSet.yonedaEquiv.injective <;>
    apply prodStdSimplex.objEquiv.injective <;>
    apply DFunLike.ext <;>
    intro j <;> fin_cases j <;> rfl

private theorem probeSquareTriangle_fst (i : Fin 2) :
    prismSimplex.{v} (m := 1) i ≫ fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v}) = stdSimplex.σ i := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases i <;> fin_cases j <;> rfl

/-- Glue the two displayed triangles to the actual time-by-arrow square. -/
def ProbeTransportTriangles.toSquare
    {K E B : SSet.{v}} {p : E ⟶ B} {P : K ⊗ (Δ[1] : SSet.{v}) ⟶ B} {s t : K ⊗ (Δ[1] : SSet.{v}) ⟶ E}
    (M : ProbeTransportTriangles p P s t) : K ⊗ ((Δ[1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v})) ⟶ E :=
  ((tensorLeft K).map_isPushout isPushout_squareTriangles).desc M.first M.second M.diagonal

/-- The two diagonal triangles of the glued square are the original fillers. -/
theorem ProbeTransportTriangles.toSquare_faces
    {K E B : SSet.{v}} {p : E ⟶ B} {P : K ⊗ (Δ[1] : SSet.{v}) ⟶ B} {s t : K ⊗ (Δ[1] : SSet.{v}) ⟶ E}
    (M : ProbeTransportTriangles p P s t) :
    (K ◁ prismSimplex (m := 1) 0) ≫ M.toSquare = M.first ∧
    (K ◁ prismSimplex (m := 1) 1) ≫ M.toSquare = M.second :=
  ⟨((tensorLeft K).map_isPushout isPushout_squareTriangles).inl_desc _ _ _,
   ((tensorLeft K).map_isPushout isPushout_squareTriangles).inr_desc _ _ _⟩

/-- The base of the glued square repeats the probe map in the arrow direction. -/
theorem ProbeTransportTriangles.toSquare_base
    {K E B : SSet.{v}} {p : E ⟶ B} {P : K ⊗ (Δ[1] : SSet.{v}) ⟶ B} {s t : K ⊗ (Δ[1] : SSet.{v}) ⟶ E}
    (M : ProbeTransportTriangles p P s t) :
    M.toSquare ≫ p = (K ◁ fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v})) ≫ P := by
  have h := (tensorLeft K).map_isPushout isPushout_squareTriangles.{v}
  apply h.hom_ext
  · change (K ◁ prismSimplex (m := 1) 0) ≫ M.toSquare ≫ p = (K ◁ prismSimplex (m := 1) 0) ≫ (K ◁ fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v})) ≫ P
    rw [← Category.assoc, M.toSquare_faces.1, M.first_base, ← Category.assoc,
      ← whiskerLeft_comp, probeSquareTriangle_fst]
  · change (K ◁ prismSimplex (m := 1) 1) ≫ M.toSquare ≫ p = (K ◁ prismSimplex (m := 1) 1) ≫ (K ◁ fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v})) ≫ P
    rw [← Category.assoc, M.toSquare_faces.2, M.second_base, ← Category.assoc,
      ← whiskerLeft_comp, probeSquareTriangle_fst]

/-- Cut a transport square along its original diagonal. -/
def probeTransportTrianglesOfSquare
    {K E B : SSet.{v}} {p : E ⟶ B} {P : K ⊗ (Δ[1] : SSet.{v}) ⟶ B} {s t : K ⊗ (Δ[1] : SSet.{v}) ⟶ E}
    (M : K ⊗ ((Δ[1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v})) ⟶ E) (hM : M ≫ p = (K ◁ fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v})) ≫ P)
    (hs : K ◁ (stdSimplex.δ (2 : Fin 3) ≫ prismSimplex (m := 1) 1) ≫ M = s)
    (ht : K ◁ (stdSimplex.δ (0 : Fin 3) ≫ prismSimplex (m := 1) 0) ≫ M = t) :
    ProbeTransportTriangles p P s t where
  first := (K ◁ prismSimplex (m := 1) 0) ≫ M
  second := (K ◁ prismSimplex (m := 1) 1) ≫ M
  first_base := by rw [Category.assoc, hM, ← Category.assoc, ← whiskerLeft_comp, probeSquareTriangle_fst]
  second_base := by rw [Category.assoc, hM, ← Category.assoc, ← whiskerLeft_comp, probeSquareTriangle_fst]
  target_face := by rwa [← Category.assoc, ← whiskerLeft_comp]
  source_face := by rwa [← Category.assoc, ← whiskerLeft_comp]
  diagonal := by simp only [← Category.assoc, ← whiskerLeft_comp, triangle_diagonal]

end
end HigherToposTheory
