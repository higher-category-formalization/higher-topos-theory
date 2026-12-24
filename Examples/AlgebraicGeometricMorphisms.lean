module

import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter6.GeometricMorphismImageFactorization
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.PresheafReflections

/-!
# An algebraic and a non-algebraic geometric morphism

1. Let `S` be the discrete space with two points and let `π : 𝒮_{/S} ⟶ 𝒮` be the étale geometric
   morphism with the inverse image `K ↦ K × S`. It is algebraic. But `π^*` is not essentially
   surjective: the inclusion of one point of `S` is not of the form `K × S ⟶ S`. So the image of a
   geometric morphism is in general larger than the essential image of its inverse image.
2. Let `𝒮^{Δ¹}` be the ∞-topos of arrows of spaces. The functor which sends a space to its identity
   is the inverse image of a geometric morphism `𝒮^{Δ¹} ⟶ 𝒮`. It is fully faithful, but not
   essentially surjective, since the arrow `∅ ⟶ *` is not an equivalence. So the morphism is not
   algebraic, and its image consists of the arrows which are equivalences.
-/

open CategoryTheory HigherToposTheory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.PresheafAmbient (PreservesSmallColimits)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.AlgebraicGeometricMorphisms

noncomputable section

/-! ### The product with a space with two points -/

/-- The discrete space with two points. -/
abbrev twoPoints : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan (ULift.{u} Bool))

/-- The space with one point. -/
abbrev point : spaces.{u} _⦋0⦌ := spaces.ofKan onePointSpace

/-- The inclusion of one of the two points. -/
def inclusion (b : Bool) : Edge point.{u} twoPoints :=
  spacesEdgeOfHom (toDiscreteKan fun _ ↦ ⟨b⟩)

/-- The inclusion of one point, as an object of the slice over the space with two points. -/
def inclusionVertex (b : Bool) : (simplicialOvercategory
    (SSet.const twoPoints : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌ :=
  overcategoryVertex (inclusion b)

/-- The path components of the space with two points. -/
private def label (c : spacesπ₀.obj (HomotopyCategory.mk twoPoints.{u})) : ULift.{u} Bool :=
  π₀DiscreteKanEquiv (ULift.{u} Bool) c

private theorem spacesπ₀_of_edge_eq (b : Bool) {s : spaces.{u} _⦋0⦌} (e : Edge s twoPoints)
    (h : e.edge = (inclusion b).edge) (c : spacesπ₀.obj (HomotopyCategory.mk s)) :
    label (spacesπ₀.map (homMk e) c) = ⟨b⟩ := by
  obtain rfl : s = point := by rw [← e.src_eq, h, Edge.src_eq]
  obtain rfl : e = inclusion b := Edge.ext h
  refine (congrArg label (spacesπ₀_map_homMk (inclusion b) c)).trans ?_
  refine Eq.trans ?_ (π₀DiscreteKanEquiv_toDiscreteKan
    (X := onePointSpace.{u}) (fun _ ↦ (⟨b⟩ : ULift.{u} Bool)) c)
  exact congrArg (fun f : onePointSpace.{u} ⟶ discreteKan (ULift.{u} Bool) ↦
    π₀DiscreteKanEquiv (ULift.{u} Bool) (mapπ₀ f.hom c)) (spacesHom_spacesEdgeOfHom _)

/-- There is no morphism over the space with two points between the inclusions of the points. -/
theorem isEmpty_hom_inclusionVertex {a b : Bool} (h : a ≠ b) :
    IsEmpty (HomotopyCategory.mk (inclusionVertex.{u} a) ⟶
      HomotopyCategory.mk (inclusionVertex.{u} b)) := by
  refine ⟨fun φ ↦ h ?_⟩
  let ψ := (overHomotopyFunctor twoPoints.{u}).map φ
  have ha := overVertexEdgeStruct_overcategoryVertex (inclusion.{u} a)
  have hb := overVertexEdgeStruct_overcategoryVertex (inclusion.{u} b)
  have hs : (simplicialOvercategoryProjection (SSet.const twoPoints.{u})).app (op ⦋0⦌)
      (inclusionVertex a) = point := simplicialOvercategoryProjection_overcategoryVertex _
  let c : spacesπ₀.obj (HomotopyCategory.mk
      ((simplicialOvercategoryProjection (SSet.const twoPoints.{u})).app (op ⦋0⦌)
        (inclusionVertex a))) :=
    cast (congrArg (fun x ↦ spacesπ₀.obj (HomotopyCategory.mk x)) hs.symm)
      (π₀.mk (X := onePointSpace.{u}.obj) PUnit.unit)
  have hψ := congrArg (fun k ↦ label (spacesπ₀.map k c)) (Over.w ψ)
  have h₁ := spacesπ₀_of_edge_eq a _ ha c
  have h₂ := spacesπ₀_of_edge_eq b _ hb (spacesπ₀.map ψ.left c)
  have h₃ : (⟨b⟩ : ULift.{u} Bool) = ⟨a⟩ := by
    refine h₂.symm.trans (Eq.trans ?_ (hψ.trans h₁))
    exact (congrArg (fun k ↦ label (k c))
      (spacesπ₀.map_comp ψ.left
      (homMk (overVertexEdgeStruct twoPoints (inclusionVertex.{u} b))))).symm
  exact (congrArg ULift.down h₃).symm

/-- **An étale, hence algebraic, morphism whose inverse image is not essentially surjective**: the
projection of the slice of spaces over the space with two points. -/
theorem exists_isAlgebraic_not_essSurj : ∃ π : GeometricMorphism.{u, u + 1}
    (simplicialOvercategory (SSet.const twoPoints : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
      spaces.{u},
    π.IsEtale ∧ π.IsAlgebraic ∧ ¬ (mapHomotopyCategory π.inverseImage).EssSurj := by
  obtain ⟨π, hπ, hE⟩ := isInfinityTopos_spaces.exists_isEtale_slice twoPoints.{u}
  refine ⟨π, hE, hE.isAlgebraic, fun h ↦ ?_⟩
  have : spaces.{u}.Quasicategory := isInfinityTopos_spaces.quasicategory_ambient
  have := quasicategory_simplicialOvercategory
    (SSet.const twoPoints : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  obtain ⟨adj⟩ := hπ.nonempty_adjunction
  obtain ⟨K, ⟨i⟩⟩ := h.mem_essImage (HomotopyCategory.mk (inclusionVertex.{u} true))
  have hs (b : Bool) : (mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const twoPoints.{u}))).obj (HomotopyCategory.mk (inclusionVertex b)) =
        HomotopyCategory.mk point :=
    congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex _)
  -- Both inclusions have the source `*`, so a map from one of them to `K × S` gives the other.
  exact (isEmpty_hom_inclusionVertex (a := false) (b := true) (by decide)).false
    (adj.homEquiv _ _ (eqToHom ((hs false).trans (hs true).symm) ≫
      (adj.homEquiv _ _).symm i.inv) ≫ i.hom)

/-! ### The constant diagrams in the ∞-topos of arrows -/

/-- The nerve of the partially ordered set `{0 < ⋯ < n}`. -/
abbrev chain (n : ℕ) : SSet.{u + 1} := nerve (ULift.{u + 1} (Fin (n + 1)))

/-- Diagrams of spaces of the shape `Δⁿ`. For `n = 1` this is the ∞-category of arrows. -/
abbrev Diagrams (n : ℕ) : SSet.{u + 1} := (ihom (chain.{u} n)).obj spaces.{u}

instance (n : ℕ) : (Diagrams.{u} n).Quasicategory := functorSimplicialSet_quasicategory _ _

/-- The diagrams of the shape `Δⁿ` form an ∞-topos. -/
theorem isInfinityTopos_diagrams (n : ℕ) : IsInfinityTopos.{u, u + 1} (Diagrams.{u} n) := by
  have : (Δ[n] : SSet.{u}).Quasicategory := quasicategory_stdSimplex n
  let e : chain.{u} n ≅ (SSet.uliftFunctor.{u + 1, u}).obj (Δ[n] : SSet.{u}).op :=
    (stdSimplex.isoNerve.{u + 1} n).symm ≪≫
      (LeanFormalizations.Quasicategories.uliftStdIso.{u, u + 1} ⦋n⦌).symm ≪≫
        (SSet.uliftFunctor.{u + 1, u}).mapIso (stdSimplex.opIso.{u} ⦋n⦌).symm
  exact isInfinityTopos_of_iso_presheaves (C := (Δ[n] : SSet.{u}))
    ((internalHom.mapIso e.op).app spaces.{u})

private theorem monotone_zero (m n : ℕ) :
    Monotone fun _ : ULift.{u + 1} (Fin (m + 1)) ↦ (⟨0⟩ : ULift.{u + 1} (Fin (n + 1))) :=
  fun _ _ _ ↦ le_rfl

/-- The functor from `{0 < 1}` to the point. -/
def collapse : ULift.{u + 1} (Fin 2) ⥤ ULift.{u + 1} (Fin 1) := (monotone_zero 1 0).functor

/-- The inclusion of `0`. -/
def bottom : ULift.{u + 1} (Fin 1) ⥤ ULift.{u + 1} (Fin 2) := (monotone_zero 0 1).functor

private def bottomAdjunction : bottom.{u} ⊣ collapse :=
  have h : GaloisConnection (fun _ : ULift.{u + 1} (Fin 1) ↦ (⟨0⟩ : ULift.{u + 1} (Fin 2)))
      fun _ ↦ ⟨0⟩ :=
    fun _ _ ↦ ⟨fun _ ↦ (Subsingleton.elim _ _).le, fun _ ↦ ULift.up_le.2 (Fin.zero_le _)⟩
  h.adjunction

/-- The functor which sends a space `K` to the arrow `id : K ⟶ K`. -/
abbrev constant : Diagrams.{u} 0 ⟶ Diagrams 1 := (pre (nerveMap collapse.{u})).app spaces.{u}

/-- The functor `K ↦ (id : K ⟶ K)` is fully faithful. -/
theorem isFullyFaithful_constant : SimplicialMap.IsFullyFaithful constant.{u} :=
  isFullyFaithful_pre_of_leftAdjoint (isQuasicategoryLeftAdjoint_nerveMap bottomAdjunction)
    (isFullyFaithful_nerveMap
      { preimage := fun {_ _} _ ↦ homOfLE (ULift.down_le.1 (Subsingleton.elim _ _).le)
        map_preimage := fun _ ↦ Subsingleton.elim _ _
        preimage_map := fun _ ↦ Subsingleton.elim _ _ })

theorem preservesSmallColimits_constant : PreservesSmallColimits.{u} constant.{u} :=
  fun {_} _ q hq ↦ (isColimitDiagram_functorSpaces_iff _).2 fun s ↦
    (isColimitDiagram_functorSpaces_iff q).1 hq ((nerveMap collapse.{u}).app (op ⦋0⦌) s)

/-- The map from the empty space to the point, as an edge of `spaces`. -/
private abbrev emptyEdge : Edge (spaces.ofKan (discreteKan PEmpty.{u + 1}))
    (spaces.ofKan (discreteKan PUnit.{u + 1})) :=
  spacesEdgeOfHom (discreteKanFunctor.{u}.map (↾PEmpty.elim))

/-- The arrow `∅ ⟶ *`. -/
def emptyToPoint : (Diagrams.{u} 1) _⦋0⦌ :=
  functionSpaceVertexEquiv (chain.{u} 1) spaces.{u}
    ((stdSimplex.isoNerve.{u + 1} 1).inv ≫ SSet.yonedaEquiv.symm emptyEdge.edge)

/-- The vertex `s` of the nerve of `{0 < 1}`. -/
private abbrev vertex (s : Fin 2) : (chain.{u} 1) _⦋0⦌ :=
  (stdSimplex.isoNerve.{u + 1} 1).hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm s)

private theorem emptyToPoint_vertex (s : Fin 2) :
    (evalAtVertex (vertex.{u} s) spaces.{u}).app (op ⦋0⦌) emptyToPoint =
      (SSet.yonedaEquiv.symm emptyEdge.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm s) := by
  refine (evalAtVertex_app_functionSpaceVertexEquiv _ _).trans ?_
  exact congrArg ((SSet.yonedaEquiv.symm emptyEdge.edge).app (op ⦋0⦌))
    (Iso.hom_inv_id_app_apply (stdSimplex.isoNerve.{u + 1} 1) (op ⦋0⦌) _)

/-- The arrow `∅ ⟶ *` is not equivalent to an identity. -/
theorem not_essentialImageProperty_emptyToPoint :
    ¬ essentialImageProperty constant.{u} (HomotopyCategory.mk emptyToPoint) := by
  rintro ⟨K, ⟨i⟩⟩
  induction K using HomotopyCategory.rec with | mk K => ?_
  let j (s : Fin 2) := (mapHomotopyCategory (evalAtVertex (vertex.{u} s) spaces.{u})).mapIso i
  have hK : (evalAtVertex (vertex.{u} 0) spaces.{u}).app (op ⦋0⦌) (constant.app (op ⦋0⦌) K) =
      (evalAtVertex (vertex.{u} 1) spaces.{u}).app (op ⦋0⦌) (constant.app (op ⦋0⦌) K) := by
    obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv (chain.{u} 0) spaces.{u}).surjective K
    rw [functionSpaceVertexEquiv_pre, evalAtVertex_app_functionSpaceVertexEquiv,
      evalAtVertex_app_functionSpaceVertexEquiv]
    exact congrArg (F.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have h₀ : (evalAtVertex (vertex.{u} 0) spaces.{u}).app (op ⦋0⦌) emptyToPoint =
      spaces.ofKan (discreteKan PEmpty.{u + 1}) := by
    have h := congrArg SSet.yonedaEquiv
      (emptyEdge.{u}.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
    rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const] at h
    exact (emptyToPoint_vertex 0).trans h
  have h₁ : (evalAtVertex (vertex.{u} 1) spaces.{u}).app (op ⦋0⦌) emptyToPoint =
      spaces.ofKan (discreteKan PUnit.{u + 1}) := by
    have h := congrArg SSet.yonedaEquiv
      (emptyEdge.{u}.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
    rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const] at h
    exact (emptyToPoint_vertex 1).trans h
  -- The values of an identity at `0` and `1` agree, so `*` would be equivalent to `∅`.
  let φ : HomotopyCategory.mk (spaces.ofKan (discreteKan PUnit.{u + 1})) ⟶
      HomotopyCategory.mk (spaces.ofKan (discreteKan PEmpty.{u + 1})) :=
    eqToHom (congrArg HomotopyCategory.mk h₁.symm) ≫ (j 1).inv ≫
      eqToHom (congrArg HomotopyCategory.mk hK.symm) ≫ (j 0).hom ≫
        eqToHom (congrArg HomotopyCategory.mk h₀)
  exact (π₀DiscreteKanEquiv PEmpty.{u + 1} (spacesπ₀.map φ
    ((π₀DiscreteKanEquiv PUnit.{u + 1}).symm ⟨⟩))).elim

theorem not_essSurj_constant : ¬ (mapHomotopyCategory constant.{u}).EssSurj :=
  fun h ↦ not_essentialImageProperty_emptyToPoint (h.mem_essImage _)

/-- **A geometric morphism which is not algebraic.** The functor `K ↦ (id : K ⟶ K)` is the inverse
image of a geometric morphism from the ∞-topos of arrows of spaces to the ∞-topos of spaces. This
morphism is not algebraic. -/
theorem exists_not_isAlgebraic : ∃ π : GeometricMorphism.{u, u + 1} (Diagrams.{u} 1) (Diagrams 0),
    π.inverseImage = constant ∧ ¬ π.IsAlgebraic := by
  obtain ⟨R, hR⟩ := (isInfinityTopos_diagrams.{u} 0).exists_rightAdjoint
    (isInfinityTopos_diagrams 1) preservesSmallColimits_constant
  let π : GeometricMorphism.{u, u + 1} (Diagrams.{u} 1) (Diagrams 0) :=
    ⟨isInfinityTopos_diagrams 1, isInfinityTopos_diagrams 0, R, constant, hR,
      isLeftExact_pre_spaces _⟩
  refine ⟨π, rfl, fun h ↦ not_essSurj_constant ?_⟩
  have := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    ((π.isAlgebraic_iff_categoricalEquivalences isFullyFaithful_constant).1 h)
      ).isEquivalence_mapHomotopyCategory
  exact this.essSurj

end

end HigherToposTheory.Examples.AlgebraicGeometricMorphisms
