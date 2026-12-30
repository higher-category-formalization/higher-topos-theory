module

public import HigherToposTheory.Chapter4.LastVertexMap
import HigherToposTheory.Chapter1.KanComplexes
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# A Kan complex is homotopy equivalent to its opposite

Reversal of simplices identifies the category of simplices of `K` with that of the opposite `K.op`.
The nerves of these categories are weakly equivalent to `K` and `K.op` by the last-vertex maps. This
gives a natural isomorphism of `K.op` and `K` in the homotopy category of Kan complexes
(`oppositeKanIso`). For a Kan complex `K` it is represented by a homotopy equivalence `K.op ⟶ K`,
which fixes the vertices up to edges (`exists_op_homotopyEquivalence`,
`map_opPoint_oppositeKanIso`).
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace CategoryOfSimplices

variable {K L : SSet.{u}}

/-- Reversal of simplices, from the category of simplices of `K` to that of `K.op`. -/
def reversal (K : SSet.{u}) : CategoryOfSimplices K ⥤ CategoryOfSimplices K.op where
  obj x := mk ((stdSimplex.opIso ⦋x.dim⦌).inv ≫ opFunctor.map x.simplex)
  map {x y} f := homMk ((stdSimplex.opIso ⦋x.dim⦌).inv ≫ opFunctor.map f.hom.left ≫
      (stdSimplex.opIso ⦋y.dim⦌).hom) (by
    change (_ ≫ _ ≫ _) ≫ _ ≫ opFunctor.map y.simplex = _ ≫ opFunctor.map x.simplex
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, w])
  map_id x := hom_ext (by simp)
  map_comp f g := hom_ext (by simp)

theorem reversal_naturality (f : K ⟶ L) :
    map f ⋙ reversal L = reversal K ⋙ map (opFunctor.map f) := by
  rfl

instance : (reversal K).Faithful where
  map_injective {x y f g} h := by
    have h' := congrArg (fun k ↦ k.hom.left) h
    change _ ≫ opFunctor.map f.hom.left ≫ _ = _ ≫ opFunctor.map g.hom.left ≫ _ at h'
    rw [cancel_epi, cancel_mono] at h'
    exact hom_ext (opEquivalence.functor.map_injective h')

instance : (reversal K).Full where
  map_surjective {x y} g := by
    let a := (stdSimplex.opIso ⦋x.dim⦌).hom ≫ g.hom.left ≫ (stdSimplex.opIso ⦋y.dim⦌).inv
    have ha : opFunctor.map (opEquivalence.functor.preimage a) = a :=
      opEquivalence.functor.map_preimage a
    refine ⟨homMk (opEquivalence.functor.preimage a) ?_, hom_ext ?_⟩
    · apply opEquivalence.functor.map_injective
      change opFunctor.map _ = opFunctor.map _
      rw [Functor.map_comp, ha]
      have h := w g
      change g.hom.left ≫ (stdSimplex.opIso ⦋y.dim⦌).inv ≫ opFunctor.map y.simplex =
        (stdSimplex.opIso ⦋x.dim⦌).inv ≫ opFunctor.map x.simplex at h
      refine (Category.assoc _ _ _).trans ?_
      exact (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans h)).trans (Iso.hom_inv_id_assoc _ _)
    · change _ ≫ opFunctor.map (opEquivalence.functor.preimage a) ≫ _ = _
      rw [ha]
      refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
      refine (Iso.inv_hom_id_assoc _ _).trans ((Category.assoc _ _ _).trans ?_)
      exact (congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)

instance : (reversal K).EssSurj where
  mem_essImage x := by
    let a := (stdSimplex.opIso ⦋x.dim⦌).hom ≫ x.simplex
    refine ⟨mk (opEquivalence.functor.preimage a), ⟨eqToIso ?_⟩⟩
    refine congrArg (fun s ↦ (mk s : CategoryOfSimplices K.op)) ?_
    change _ ≫ opFunctor.map (opEquivalence.functor.preimage a) = _
    exact (congrArg (_ ≫ ·) (opEquivalence.functor.map_preimage a)).trans
      (Iso.inv_hom_id_assoc _ _)

instance : (reversal K).IsEquivalence where

end CategoryOfSimplices

private theorem isIso_lastVertex (K : SSet.{u}) :
    IsIso (toKanHomotopyCategory.map (categoryOfSimplicesLastVertex K)) :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex K)

private theorem isIso_reversal (K : SSet.{u}) :
    IsIso (toKanHomotopyCategory.map (nerveMap (CategoryOfSimplices.reversal K))) :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence _)

private def reversalZigzag (K : SSet.{u}) :
    toKanHomotopyCategory.obj K ≅ toKanHomotopyCategory.obj K.op :=
  letI := isIso_lastVertex K
  letI := isIso_lastVertex K.op
  letI := isIso_reversal K
  (asIso (toKanHomotopyCategory.map (categoryOfSimplicesLastVertex K))).symm ≪≫
    asIso (toKanHomotopyCategory.map (nerveMap (CategoryOfSimplices.reversal K))) ≪≫
      asIso (toKanHomotopyCategory.map (categoryOfSimplicesLastVertex K.op))

/-- In the homotopy category of Kan complexes, every simplicial set is naturally isomorphic to its
opposite. -/
def oppositeKanIso : opFunctor.{u} ⋙ toKanHomotopyCategory ≅ toKanHomotopyCategory :=
  (NatIso.ofComponents (F := toKanHomotopyCategory.{u}) (G := opFunctor.{u} ⋙ toKanHomotopyCategory)
      reversalZigzag fun {K L} f ↦ by
    have h₁ := congrArg toKanHomotopyCategory.map (categoryOfSimplicesLastVertex_naturality f)
    have h₂ := congrArg toKanHomotopyCategory.map
      (categoryOfSimplicesLastVertex_naturality (opFunctor.map f))
    have h₃ := congrArg (fun F : CategoryOfSimplices K ⥤
      CategoryOfSimplices L.op ↦ toKanHomotopyCategory.map (nerveMap F))
      (CategoryOfSimplices.reversal_naturality f)
    simp only [Functor.map_comp] at h₁ h₂
    change toKanHomotopyCategory.map (nerveMap (CategoryOfSimplices.map f) ≫
        nerveMap (CategoryOfSimplices.reversal L)) =
      toKanHomotopyCategory.map (nerveMap (CategoryOfSimplices.reversal K) ≫
        nerveMap (CategoryOfSimplices.map (opFunctor.map f))) at h₃
    simp only [Functor.map_comp] at h₃
    have := isIso_lastVertex K
    have := isIso_lastVertex L
    dsimp [reversalZigzag]
    rw [← cancel_epi (toKanHomotopyCategory.map (categoryOfSimplicesLastVertex K))]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    rw [← reassoc_of% h₁, IsIso.hom_inv_id_assoc, reassoc_of% h₃, h₂]).symm

/-- **A Kan complex is homotopy equivalent to its opposite.** The equivalence sends a vertex to a
vertex in the same path component. -/
theorem exists_op_homotopyEquivalence (K : SSet.{u}) [K.KanComplex] [K.op.KanComplex] :
    ∃ d : K.op ⟶ K, HasSimplicialHomotopyInverse d ∧
      toKanHomotopyCategory.map d = oppositeKanIso.hom.app K := by
  obtain ⟨d, hd⟩ := surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory
    (oppositeKanIso.hom.app K)
  refine ⟨d, (isIso_toKanHomotopyCategory_map_iff_of_kan d).1 ?_, hd⟩
  rw [hd]
  infer_instance

private theorem subsingleton_end_point :
    Subsingleton (toKanHomotopyCategory.{u}.obj Δ[0] ⟶ toKanHomotopyCategory.obj Δ[0]) := by
  have : (Δ[0] : SSet.{u}).KanComplex := by
    apply (kanComplex_iff_hornFilling _).2
    intro n i f
    exact ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory a
  obtain ⟨b, rfl⟩ := surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory b
  exact congrArg _ (stdSimplex.isTerminalObj₀.hom_ext a b)

/-- The isomorphism of `K.op` and `K` in the homotopy category of Kan complexes takes the point of
`K.op` given by a point `z` of `K` to the class of `z`. -/
theorem map_opPoint_oppositeKanIso {K : SSet.{u}} (z : (Δ[0] : SSet.{u}) ⟶ K) :
    toKanHomotopyCategory.map ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map z) ≫
      oppositeKanIso.hom.app K = toKanHomotopyCategory.map z := by
  have := subsingleton_end_point.{u}
  have h := oppositeKanIso.hom.naturality z
  rw [Functor.map_comp, Category.assoc]
  refine (congrArg (_ ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) (Subsingleton.elim _ (𝟙 _))).trans (Category.id_comp _)

end

end HigherToposTheory
