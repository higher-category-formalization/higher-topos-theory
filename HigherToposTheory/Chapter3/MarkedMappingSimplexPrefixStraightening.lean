module

public import HigherToposTheory.Chapter3.MarkedMappingSimplexPrefix
public import HigherToposTheory.Chapter3.MarkedPresheafFullyFaithfulExtension
public import HigherToposTheory.Chapter3.MarkedStraighteningRestriction
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import HigherToposTheory.Chapter1.CoherentPosetHom
import LeanFormalizations.Quasicategories.SimplicialThickeningJoin

public section

open CategoryTheory CategoryTheory.EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev lastFace (n : ℕ) : ⦋n⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.δ (Fin.last (n + 1))

private theorem lastFace_apply {n : ℕ} (i : Fin (n + 1)) :
    (lastFace n).toOrderHom i = i.castSucc :=
  congrFun Fin.succAbove_last i

private theorem isIso_cosimplicialThickening_lastFace (n : ℕ)
    (x y : cosimplicialThickening.{u}.obj ⦋n⦌) :
    IsIso ((cosimplicialThickening.{u}.map (lastFace n)).map x y) := by
  let f : ULift.{u} (Fin (n + 1)) →o ULift.{u} (Fin (n + 2)) :=
    (lastFace n).toOrderHom.uliftMap
  have hf : StrictMono f := by
    intro a b h
    change a.down < b.down at h
    change (lastFace n).toOrderHom a.down < (lastFace n).toOrderHom b.down
    simpa only [lastFace_apply, Fin.castSucc_lt_castSucc_iff] using h
  have hc : Set.OrdConnected (Set.range f) := by
    constructor
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ z hz
    have hb : (f b).down.val = b.down.val := congrArg Fin.val (lastFace_apply b.down)
    have hz' : z.down.val < n + 1 := lt_of_le_of_lt
      (show z.down.val ≤ (f b).down.val from hz.2) (hb.symm ▸ b.down.isLt)
    refine ⟨ULift.up ⟨z.down.val, hz'⟩, ?_⟩
    apply ULift.ext
    change (lastFace n).toOrderHom ⟨z.down.val, hz'⟩ = z.down
    rw [lastFace_apply]
    exact Fin.ext rfl
  exact isIso_simplicialThickening_map f hf hc x y

private theorem isIso_coherentRealization_stdSimplexMap {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌)
    (hg : ∀ a b : cosimplicialThickening.{u}.obj ⦋m⦌,
      IsIso ((cosimplicialThickening.{u}.map g).map a b))
    (x y : coherentRealization.{u}.obj Δ[m]) :
    IsIso ((coherentRealization.{u}.map (stdSimplex.map g)).map x y) := by
  let A := coherentRealizationStdSimplexIso.{u}.app ⦋m⦌
  let B := coherentRealizationStdSimplexIso.{u}.app ⦋n⦌
  let L := coherentRealization.{u}.map (stdSimplex.map g)
  let T := cosimplicialThickening.{u}.map g
  have h : L ≫ B.hom = A.hom ≫ T :=
    coherentRealizationStdSimplexIso.hom.naturality g
  have hA := EndpointChain.homMap_isIso A x y
  have hB := EndpointChain.homMap_isIso B (L.obj x) (L.obj y)
  have hT := hg (A.hom.obj x) (A.hom.obj y)
  have hComp : IsIso ((A.hom ≫ T).map x y) := by
    change IsIso ((A.hom.map x y) ≫ T.map (A.hom.obj x) (A.hom.obj y))
    infer_instance
  have hL : IsIso ((L ≫ B.hom).map x y) := by rw [h]; exact hComp
  change IsIso (L.map x y ≫ B.hom.map (L.obj x) (L.obj y)) at hL
  change IsIso (L.map x y)
  exact IsIso.of_isIso_comp_right (L.map x y) (B.hom.map (L.obj x) (L.obj y))

/-- The last coface realizes to a simplicial functor inducing isomorphisms on Homs. -/
theorem isIso_coherentRealization_lastFace (n : ℕ)
    (x y : coherentRealization.{u}.obj Δ[n]) :
    IsIso ((coherentRealization.{u}.map (stdSimplex.δ (Fin.last (n + 1)))).map x y) :=
  isIso_coherentRealization_stdSimplexMap (lastFace n) (isIso_cosimplicialThickening_lastFace n) x y

/-- An individual vertex also realizes to a simplicial functor inducing isomorphisms on Homs. -/
theorem isIso_coherentRealization_mappingSimplexVertex {n : ℕ} (i : Fin (n + 1))
    (x y : coherentRealization.{u}.obj Δ[0]) :
    IsIso ((coherentRealization.{u}.map (cartesianMappingSimplexVertexMap i)).map x y) := by
  apply isIso_coherentRealization_stdSimplexMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) _ x y
  intro a b
  let f : ULift.{u} (Fin 1) →o ULift.{u} (Fin (n + 1)) :=
    (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).toOrderHom.uliftMap
  have hf : StrictMono f := by
    intro a b h
    exact ((Subsingleton.elim a b).not_lt h).elim
  have hc : Set.OrdConnected (Set.range f) := by
    constructor
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ z hz
    rw [Subsingleton.elim b a] at hz
    exact ⟨a, le_antisymm hz.1 hz.2⟩
  exact isIso_simplicialThickening_map f hf hc a b


open MarkedSimplicialPresheafDiagram

/-- Over the last face, evaluation after changing the base agrees with
evaluation of the original straightening at the corresponding old label. -/
def markedStraighteningLastFaceEvaluationIso (n : ℕ)
    (x : coherentRealization.{u}.obj Δ[n]) :
    coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.{u}.obj Δ[n])) ⋙ evaluate x ≅
    Over.map (MarkedSSet.sharp.map (stdSimplex.δ (Fin.last (n + 1)))) ⋙
      coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.{u}.obj Δ[n + 1])) ⋙
      evaluate ((coherentRealization.{u}.map (stdSimplex.δ (Fin.last (n + 1)))).obj x) := by
  let j : (Δ[n] : SSet.{u}) ⟶ Δ[n + 1] := stdSimplex.δ (Fin.last (n + 1))
  let i := coherentRealization.map j
  let F := coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj Δ[n]))
  let G := coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj Δ[n + 1]))
  let M := Over.map (MarkedSSet.sharp.map j)
  haveI : ∀ a b, IsIso (i.map a b) := isIso_coherentRealization_lastFace n
  have h : M ⋙ G ≅ F ⋙ extend i := by
    have e := coherentMarkedStraighteningRestriction j (𝟙 (coherentRealization.obj Δ[n + 1]))
    rw [Category.comp_id] at e
    exact e
  exact Functor.isoWhiskerLeft F (extendUnitValueNatIso i x) ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight h.symm _ ≪≫ Functor.associator _ _ _


end

end HigherToposTheory
