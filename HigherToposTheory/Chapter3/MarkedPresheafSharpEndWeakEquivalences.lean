module

public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndFibrations
public import HigherToposTheory.Chapter1.GeometricKanComparison
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps
import Mathlib.AlgebraicTopology.ModelCategory.Instances

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {D : SmallSimplicialCategory.{u}}

local notation "C" => MarkedSimplicialPresheafDiagram D

variable [ModelCategory (MarkedSimplicialPresheafDiagram D)]
  (hC : cofibrations (MarkedSimplicialPresheafDiagram D) = projectiveCofibrations D)
  (hF : fibrations (MarkedSimplicialPresheafDiagram D) = projectiveFibrations D)
  (Z : MarkedSimplicialPresheafDiagram D) [IsFibrant Z]

include hC hF

private theorem markedSharpDiagramEnd_kan_of_model (A : C) [IsCofibrant A] :
    (markedSharpDiagramEnd A Z).KanComplex :=
  kanComplex_markedSharpDiagramEnd (hC ▸ mem_cofibrations (initial.to A)) Z
    (hF ▸ mem_fibrations (terminal.from Z))

private theorem geometricWeakEquivalence_markedSharpEndPrecomp_of_trivialCofibration
    {A B : C} (i : A ⟶ B) [Cofibration i] [WeakEquivalence i] :
    simplicialGeometricWeakEquivalences (markedSharpEndPrecomp i Z) := by
  let hZ : projectiveFibrations D (terminal.from Z) := hF ▸ mem_fibrations _
  have hiF : projectiveTrivialCofibrations D i := by
    change (projectiveFibrations D).llp i
    rw [← hF, fibrations_llp]
    exact ⟨mem_cofibrations i, mem_weakEquivalences i⟩
  let : Fibration (markedSharpEndPrecomp i Z) :=
    fibration_markedSharpEndPrecomp i (hC ▸ mem_cofibrations i) Z hZ
  exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1
    (rlp_monomorphisms_markedSharpEndPrecomp i hiF Z hZ)

/-- The original sharply parametrized end sends projective weak
equivalences between cofibrant sources to geometric weak equivalences. -/
theorem geometricWeakEquivalence_markedSharpEndPrecomp
    {A B : C} [IsCofibrant A] [IsCofibrant B] (f : A ⟶ B) [WeakEquivalence f] :
    simplicialGeometricWeakEquivalences (markedSharpEndPrecomp f Z) := by
  let T := markedSharpEndSourceFunctor Z
  let w := coprod.desc f (𝟙 B)
  let U := factorizationData (cofibrations C) (trivialFibrations C) w
  let i := coprod.inl ≫ U.i
  let j := coprod.inr ≫ U.i
  have hi : i ≫ U.p = f := (Category.assoc _ _ _).trans
    ((congrArg (coprod.inl ≫ ·) U.fac).trans (coprod.inl_desc _ _))
  have hj : j ≫ U.p = 𝟙 B := (Category.assoc _ _ _).trans
    ((congrArg (coprod.inr ≫ ·) U.fac).trans (coprod.inr_desc _ _))
  let : WeakEquivalence U.p := (weakEquivalence_iff _).2 U.hp.2
  let : Cofibration U.i := (cofibration_iff _).2 U.hi
  let : Cofibration i := inferInstance
  let : Cofibration j := inferInstance
  let : WeakEquivalence (i ≫ U.p) := by rw [hi]; infer_instance
  let : WeakEquivalence (j ≫ U.p) := by rw [hj]; infer_instance
  let : WeakEquivalence i := weakEquivalence_of_postcomp i U.p
  let : WeakEquivalence j := weakEquivalence_of_postcomp j U.p
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    dsimp only [W]
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hI : W (T.map i.op) := geometricWeakEquivalence_markedSharpEndPrecomp_of_trivialCofibration hC hF Z i
  have hJ : W (T.map j.op) := geometricWeakEquivalence_markedSharpEndPrecomp_of_trivialCofibration hC hF Z j
  have hPJ : T.map U.p.op ≫ T.map j.op = 𝟙 _ := by
    rw [← T.map_comp, ← op_comp, hj]
    exact T.map_id (op B)
  have hPI : T.map U.p.op ≫ T.map i.op = T.map f.op := by
    rw [← T.map_comp, ← op_comp, hi]
  have hId : W (𝟙 (T.obj (op B))) := by
    exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 inferInstance
  have hP : W (T.map U.p.op) := W.of_postcomp _ _ hJ (hPJ.symm ▸ hId)
  change W (T.map f.op)
  exact hPI ▸ W.comp_mem _ _ hP hI

/-- In the cofibrant–fibrant mapping end, precomposition by an original
projective weak equivalence has a simplicial homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_markedSharpEndPrecomp
    {A B : C} [IsCofibrant A] [IsCofibrant B] (f : A ⟶ B) [WeakEquivalence f] :
    HasSimplicialHomotopyInverse (markedSharpEndPrecomp f Z) := by
  let : (markedSharpDiagramEnd A Z).KanComplex := markedSharpDiagramEnd_kan_of_model hC hF Z A
  let : (markedSharpDiagramEnd B Z).KanComplex := markedSharpDiagramEnd_kan_of_model hC hF Z B
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (geometricWeakEquivalence_markedSharpEndPrecomp hC hF Z f))

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
