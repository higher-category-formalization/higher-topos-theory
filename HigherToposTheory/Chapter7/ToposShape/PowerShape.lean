module

public import HigherToposTheory.Chapter6.ProductInfinityTopos
public import HigherToposTheory.Chapter7.ToposShape.ShapeEquivalence
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.SkyscraperSheaves
import HigherToposTheory.Chapter7.YonedaPathComponents
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# The shape of a power of the ∞-topos of spaces

For a small set `ι`, the ∞-topos `𝒮 ^ ι` is the ∞-topos of sheaves of spaces on the discrete space
`ι`. Its geometric morphism to `𝒮` has the diagonal functor as inverse image
(`powerMorphism`), so the shape sends a space `K` to the power `K ^ ι`. This formula is not proved
here. If `ι` has at least two elements, then the diagonal is not fully faithful
(`not_isFullyFaithful_diagonal`). So the shape is not the final pro-space
(`not_nonempty_toposShape_powerMorphism_iso_id`), and the geometric morphism to `𝒮` is not a shape
equivalence (`not_isShapeEquivalence_powerMorphism`).
-/

public section

open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

private abbrev setsToSpaces : nerve (AsSmall.{u + 1} (Type u)) ⟶ spaces.{u} :=
  discreteSpacesDiagram AsSmall.down

/-- There are objects of `𝒮` with two different morphisms in the homotopy category. -/
private theorem exists_homMk_ne :
    ∃ (x y : spaces.{u} _⦋0⦌) (a b : Edge x y), homMk a ≠ homMk b := by
  let J := AsSmall.{u + 1} (Type u)
  let j : J := ⟨PUnit.{u + 1}⟩
  let k : J := ⟨ULift.{u} Bool⟩
  let f (t : Bool) : j ⟶ k := AsSmall.up.map (↾fun _ : PUnit.{u + 1} ↦ ULift.up.{u} t)
  refine ⟨_, _, (nerve.edgeMk (f true)).map setsToSpaces, (nerve.edgeMk (f false)).map setsToSpaces,
    fun h ↦ ?_⟩
  let c := (discreteSpacesDiagramπ₀Equiv (rfl : setsToSpaces.{u} = _) j).symm PUnit.unit
  have h₁ := discreteSpacesDiagramπ₀Equiv_map (rfl : setsToSpaces.{u} = _) (f true) c
  have h₂ := discreteSpacesDiagramπ₀Equiv_map (rfl : setsToSpaces.{u} = _) (f false) c
  have h₃ := h₁.symm.trans ((congrArg (discreteSpacesDiagramπ₀Equiv (rfl : setsToSpaces.{u} = _) k)
    ((spacesπ₀_map_homMk _ c).symm.trans
      ((ConcreteCategory.congr_hom (congrArg spacesπ₀.map h) c).trans
        (spacesπ₀_map_homMk _ c)))).trans h₂)
  exact Bool.noConfusion (congrArg ULift.down h₃)

variable (ι : Type (u + 1))

/-- The diagonal functor `𝒮 ⟶ 𝒮 ^ ι`. -/
@[expose] def diagonal : spaces.{u} ⟶ ∏ᶜ fun _ : ι ↦ spaces.{u} := Pi.lift fun _ ↦ 𝟙 _

/-- The components of the diagonal are identities. -/
@[reassoc (attr := simp)]
theorem diagonal_π (i : ι) : diagonal ι ≫ Pi.π _ i = 𝟙 spaces.{u} := by
  rw [diagonal, Pi.lift_comp_π]

private theorem diagonal_exact [Small.{u} ι] : IsLeftExact (diagonal ι) ∧
    ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (c : simplicialRightCone K ⟶ spaces.{u}),
      IsColimitDiagram c → IsColimitDiagram (c ≫ diagonal ι) := by
  refine (isLeftExact_and_preservesColimits_pi_iff isInfinityTopos_spaces
    (fun _ ↦ isInfinityTopos_spaces) (diagonal ι)).2 fun i ↦ ?_
  rw [diagonal_π]
  exact ⟨isProSpace_id.isLeftExact, fun K _ c hc ↦
    (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc⟩

private theorem exists_rightAdjoint_diagonal [Small.{u} ι] :
    ∃ g, IsQuasicategoryLeftAdjoint (diagonal ι) g :=
  isInfinityTopos_spaces.exists_rightAdjoint (isInfinityTopos_pi fun _ ↦ isInfinityTopos_spaces)
    fun {K} _ c hc ↦ (diagonal_exact ι).2 K c hc

/-- The geometric morphism from `𝒮 ^ ι` to `𝒮` whose inverse image is the diagonal. -/
def powerMorphism [Small.{u} ι] :
    GeometricMorphism.{u, u + 1} (∏ᶜ fun _ : ι ↦ spaces.{u}) spaces.{u} where
  sourceTopos := isInfinityTopos_pi fun _ ↦ isInfinityTopos_spaces
  targetTopos := isInfinityTopos_spaces
  pushforward := (exists_rightAdjoint_diagonal ι).choose
  inverseImage := diagonal ι
  adjunction := (exists_rightAdjoint_diagonal ι).choose_spec
  leftExact := (diagonal_exact ι).1

/-- The inverse image of `powerMorphism` is the diagonal. -/
@[simp]
theorem powerMorphism_inverseImage [Small.{u} ι] :
    (powerMorphism ι).inverseImage = diagonal ι := by rw [powerMorphism]

private theorem homMk_eq_of_edge_eq {C : SSet.{u}} {x y x' y' : C _⦋0⦌} {a b : Edge x y}
    {a' b' : Edge x' y'} (ha : a.edge = a'.edge) (hb : b.edge = b'.edge)
    (h : homMk a' = homMk b') : homMk a = homMk b := by
  obtain rfl : x = x' := a.src_eq.symm.trans ((congrArg (C.δ 1) ha).trans a'.src_eq)
  obtain rfl : y = y' := a.tgt_eq.symm.trans ((congrArg (C.δ 0) ha).trans a'.tgt_eq)
  rwa [Edge.ext ha, Edge.ext hb]

/-- The diagonal is not fully faithful if `ι` has two different elements. -/
theorem not_isFullyFaithful_diagonal [Nontrivial ι] :
    ¬ SimplicialMap.IsFullyFaithful (diagonal ι) := by
  classical
  intro h
  obtain ⟨ff⟩ := h.ordinary
  obtain ⟨x, y, a, b, hab⟩ := exists_homMk_ne.{u}
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let e (k : ι) : Edge x y := if k = i then a else b
  let P : SSet.{u + 1} := ∏ᶜ fun _ : ι ↦ spaces.{u}
  let m : (Δ[1] : SSet.{u + 1}) ⟶ P := Pi.lift fun k ↦ yonedaEquiv.symm (e k).edge
  have hm (k : ι) : (Pi.π (fun _ : ι ↦ spaces.{u}) k).app _ (yonedaEquiv m) = (e k).edge := by
    have h₁ : m ≫ Pi.π (fun _ : ι ↦ spaces.{u}) k = yonedaEquiv.symm (e k).edge :=
      limit.lift_π _ _
    exact (yonedaEquiv_comp _ _).symm.trans
      ((congrArg yonedaEquiv h₁).trans (Equiv.apply_symm_apply _ _))
  have hD (k : ι) (z : spaces.{u} _⦋0⦌) :
      (Pi.π (fun _ : ι ↦ spaces.{u}) k).app _ ((diagonal ι).app _ z) = z :=
    ConcreteCategory.congr_hom (congr_app (diagonal_π ι k) (op ⦋0⦌)) z
  have hext {v w : P _⦋0⦌} (hvw : ∀ k, (Pi.π (fun _ : ι ↦ spaces.{u}) k).app _ v =
      (Pi.π (fun _ : ι ↦ spaces.{u}) k).app _ w) : v = w := by
    apply yonedaEquiv.symm.injective
    refine Pi.hom_ext _ _ fun k ↦ yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hvw k
  have nat (k : ι) (i : Fin 2) :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_naturality (Pi.π (fun _ : ι ↦ spaces.{u}) k) i)
      (SSet.yonedaEquiv (X := P) m)
  let E : Edge ((diagonal ι).app _ x) ((diagonal ι).app _ y) := Edge.mk (yonedaEquiv m)
    (hext fun k ↦ ((nat k 1).trans
      ((congrArg _ (hm k)).trans (e k).src_eq)).trans (hD k x).symm)
    (hext fun k ↦ ((nat k 0).trans
      ((congrArg _ (hm k)).trans (e k).tgt_eq)).trans (hD k y).symm)
  obtain ⟨c, hc⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (X := spaces.{u}) (x := .mk x) (y := .mk y) (ff.preimage (X := .mk x) (Y := .mk y) (homMk E))
  have hE : homMk (c.map (diagonal ι)) = homMk E :=
    (congrArg (mapHomotopyCategory (diagonal ι)).map hc).trans
      (ff.map_preimage (X := .mk x) (Y := .mk y) (homMk E))
  have key (k : ι) : homMk c = homMk (e k) := by
    refine homMk_eq_of_edge_eq (a' := (c.map (diagonal ι)).map (Pi.π _ k))
      (b' := E.map (Pi.π _ k)) (ConcreteCategory.congr_hom
      (congr_app (diagonal_π ι k) (op ⦋1⦌)) c.edge).symm (hm k).symm ?_
    exact congrArg (mapHomotopyCategory (Pi.π (fun _ : ι ↦ spaces.{u}) k)).map hE
  refine hab ?_
  have h₁ := key i
  have h₂ := key j
  simp only [e, ite_eq_left, ite_eq_right hij.symm] at h₁ h₂
  exact h₁.symm.trans h₂

/-- **A power of `𝒮` with at least two factors does not have trivial shape.** -/
theorem not_nonempty_toposShape_powerMorphism_iso_id [Small.{u} ι] [Nontrivial ι] :
    ¬ Nonempty (HomotopyCategory.mk (toposShape (powerMorphism ι)) ≅
      HomotopyCategory.mk (proVertex (𝟙 spaces.{u}) isProSpace_id)) := by
  rw [nonempty_toposShape_iso_id_iff, powerMorphism_inverseImage]
  exact not_isFullyFaithful_diagonal ι

/-- The geometric morphism from a power of `𝒮` with at least two factors to `𝒮` is not a shape
equivalence. For two factors this is the projection from two points to one point. -/
theorem not_isShapeEquivalence_powerMorphism [Small.{u} ι] [Nontrivial ι] :
    ¬ IsShapeEquivalence (powerMorphism ι) (identityMorphism (powerMorphism ι).targetTopos) := by
  rw [isShapeEquivalence_identityMorphism_iff, powerMorphism_inverseImage]
  exact not_isFullyFaithful_diagonal ι

end

end HigherToposTheory.ToposShape
