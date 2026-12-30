module

public import HigherToposTheory.Chapter2.CoherentNerveMappingVertices
public import HigherToposTheory.Chapter2.StrongFinality
public import HigherToposTheory.Chapter6.FinalInfinityTopos
public import HigherToposTheory.Chapter7.ToposShape.ShapeFunctor
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter6.GeometricMorphismCategories

/-!
# The shape functor on all of `RTop`, via the final ∞-topos

[HTT Remark 7.1.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=732). The shape functor
`shapeFunctor` of `HigherToposTheory.Chapter7.ToposShape.ShapeFunctor` needs a geometric morphism
to `𝒮` at every vertex. By HTT Proposition 6.3.4.1 (`isFinal_spaces_rTop`), `𝒮` is a final object
of `RTop`, so the projection `RTop_{/𝒮} ⟶ RTop` is a trivial Kan fibration. This file uses that
fact to make the shape functor unconditional on the homotopy category of `RTop`.

* `rTopOverSpaces`: the overcategory `RTop_{/𝒮}`, and `trivialKanFibrations_rTopOverSpacesProjection`:
  its projection to `RTop` is a trivial Kan fibration.
* `rTopOverSpacesSection`: a section `RTop ⟶ RTop_{/𝒮}` of that projection, a map of
  ∞-categories which sends an ∞-topos `X` to a geometric morphism `X ⟶ 𝒮`. Any two sections are
  homotopic over `RTop` (`areHomotopic_of_sections_rTopOverSpaces`).
* `overSpacesMorphism x`: the geometric morphism to `𝒮` at the vertex `x` given by the section.
  Its pushforward is the functor of the edge `overSpacesEdge x` of `RTop`.
* `shapeFunctorRTop`: the functor `hRTop ⥤ hPro(𝒮)` of HTT Remark 7.1.6.5, with no choice left to
  the user. It agrees with `shapeFunctor (𝟙 rTop) Q` for every choice `Q`
  (`shapeFunctorRTopIso`), sends the vertex of an ∞-topos `X` to `Sh(X)`
  (`nonempty_shapeFunctorRTop_obj_iso`) and an edge to the morphism of shapes of its geometric
  morphism (`shapeFunctorRTop_map_homMk`).
* `toposesOverSpaces_eq_top`: the subcomplex `toposesOverSpaces` is all of `rTop`.

**Scope.** The coherent functor of ∞-categories `RTop ⟶ Pro(𝒮)` asserted by HTT Remark 7.1.6.6
is not constructed here. The section `rTopOverSpacesSection` is the coherent first half of that
construction; the second half, a map of ∞-categories `RTop_{/𝒮} ⟶ Pro(𝒮)` sending `q` to `q_* q^*`,
is not treated.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

/-! ### The overcategory `RTop_{/𝒮}` -/

/-- The vertex `𝒮` of `rTop` as a map from `Δ[0]`. -/
abbrev spacesRTopPoint : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) :=
  SSet.const spacesRTopVertex.{u}

/-- The overcategory `RTop_{/𝒮}` of ∞-topoi over the ∞-topos of spaces. -/
abbrev rTopOverSpaces : SSet.{u + 2} := simplicialOvercategory spacesRTopPoint.{u}

/-- The projection `RTop_{/𝒮} ⟶ RTop`. -/
abbrev rTopOverSpacesProjection : rTopOverSpaces.{u} ⟶ (rTop.{u} : SSet.{u + 2}) :=
  simplicialOvercategoryProjection spacesRTopPoint.{u}

/-- `RTop_{/𝒮}` is an ∞-category. -/
instance quasicategory_rTopOverSpaces : rTopOverSpaces.{u}.Quasicategory :=
  quasicategory_simplicialOvercategory _

/-- **HTT Proposition 6.3.4.1, for the overcategory.** The projection `RTop_{/𝒮} ⟶ RTop` is a
trivial Kan fibration, because `𝒮` is a final object of `RTop`. -/
theorem trivialKanFibrations_rTopOverSpacesProjection :
    trivialKanFibrations rTopOverSpacesProjection.{u} :=
  (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 isFinal_spaces_rTop

/-- The projection `RTop_{/𝒮} ⟶ RTop` has a section, as does every trivial Kan fibration. -/
theorem exists_section_rTopOverSpaces :
    ∃ s : (rTop.{u} : SSet.{u + 2}) ⟶ rTopOverSpaces.{u},
      s ≫ rTopOverSpacesProjection.{u} = 𝟙 _ := by
  have hp := trivialKanFibrations_rTopOverSpacesProjection.{u}
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp
  let B : SSet.{u + 2} := rTop.{u}
  let i : (⊥ : B.Subcomplex).toSSet ⟶ B := (⊥ : B.Subcomplex).ι
  have := hp i inferInstance
  have sq : CommSq (Subcomplex.isInitialBot.to rTopOverSpaces.{u}) i rTopOverSpacesProjection
      (𝟙 B) := ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-- A section `RTop ⟶ RTop_{/𝒮}` of the projection: a map of ∞-categories which chooses a
geometric morphism to `𝒮` from every ∞-topos, coherently in geometric morphisms. -/
def rTopOverSpacesSection : (rTop.{u} : SSet.{u + 2}) ⟶ rTopOverSpaces.{u} :=
  exists_section_rTopOverSpaces.choose

/-- `rTopOverSpacesSection` is a section of the projection `RTop_{/𝒮} ⟶ RTop`. -/
@[simp]
theorem rTopOverSpacesSection_projection :
    rTopOverSpacesSection.{u} ≫ rTopOverSpacesProjection.{u} = 𝟙 _ :=
  exists_section_rTopOverSpaces.choose_spec

/-- **The section is unique up to homotopy.** Any two sections of `RTop_{/𝒮} ⟶ RTop` are
homotopic maps `RTop ⟶ RTop_{/𝒮}`. -/
theorem areHomotopic_of_sections_rTopOverSpaces
    {s₁ s₂ : (rTop.{u} : SSet.{u + 2}) ⟶ rTopOverSpaces.{u}}
    (hs₁ : s₁ ≫ rTopOverSpacesProjection.{u} = 𝟙 _)
    (hs₂ : s₂ ≫ rTopOverSpacesProjection.{u} = 𝟙 _) : AreHomotopic s₁ s₂ := by
  let B : SSet.{u + 2} := rTop.{u}
  let J := SSet.coherentIso.{u + 2}
  have := coherentIso_kanComplex.{u + 2}
  let i₀ : B ⟶ B ⊗ J := lift (𝟙 B) (SSet.const SSet.coherentIso.x₀)
  let i₁ : B ⟶ B ⊗ J := lift (𝟙 B) (SSet.const SSet.coherentIso.x₁)
  let i : B ⨿ B ⟶ B ⊗ J := coprod.desc i₀ i₁
  have hi : Mono i := mono_coprod_desc_const_endpoints B J coherentIso_x₀_ne_x₁
  have hp := trivialKanFibrations_rTopOverSpacesProjection.{u}
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp
  have := hp i hi
  have sq : CommSq (coprod.desc s₁ s₂) i rTopOverSpacesProjection (fst B J) := ⟨by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, hs₁, coprod.inl_desc_assoc, lift_fst]
    · rw [coprod.inr_desc_assoc, hs₂, coprod.inr_desc_assoc, lift_fst]⟩
  refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ s₁ s₂).2 ⟨sq.lift, ?_, ?_⟩
  · have h0 := congrArg (coprod.inl ≫ ·) sq.fac_left
    simp only [i, coprod.inl_desc_assoc, coprod.inl_desc] at h0
    exact h0
  · have h1 := congrArg (coprod.inr ≫ ·) sq.fac_left
    simp only [i, coprod.inr_desc_assoc, coprod.inr_desc] at h1
    exact h1

/-! ### The geometric morphisms to `𝒮` given by the section -/

/-- The vertex of the right mapping space `Hom^R(x, 𝒮)` given by the section at `x`. -/
def overSpacesVertex (x : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    (rightMappingSpace x spacesRTopVertex.{u}) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.const x ≫ rTopOverSpacesSection.{u}) (𝟙 Δ[0]) (by
    rw [Category.assoc, rTopOverSpacesSection_projection, Category.comp_id, Category.id_comp]))

/-- The edge `x ⟶ 𝒮` of `rTop` chosen by the section at `x`. -/
def overSpacesEdge (x : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) : Edge x spacesRTopVertex.{u} :=
  rightMappingSpaceEdgeEquiv x spacesRTopVertex.{u} (overSpacesVertex x)

/-- The ∞-category at the vertex `toposVertex hX` of `rTop` is `X`. -/
theorem vertexCarrier_toposVertex_eq {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    vertexCarrier (toposVertex hX).1 = X := by
  simp only [toposVertex, vertexCarrier, Equiv.apply_symm_apply, toSmallQuasicategory]

/-- The ∞-category at the vertex `𝒮` of `rTop` is `spaces`. -/
theorem vertexCarrier_spacesRTopVertex : vertexCarrier spacesRTopVertex.{u}.1 = spaces.{u} :=
  vertexCarrier_toposVertex_eq isInfinityTopos_spaces.{u}

/-- A geometric morphism transported along an equality of its target. -/
private def castTarget {X Y Y' : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    (h : Y = Y') : GeometricMorphism.{u, u + 1} X Y' :=
  h ▸ p

private theorem castTarget_pushforward {X Y Y' : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) (h : Y = Y') :
    (castTarget p h).pushforward = p.pushforward ≫ eqToHom h := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]
  rfl

/-- The geometric morphism from the ∞-topos at `x` to `𝒮` chosen by the section
`rTopOverSpacesSection`. -/
def overSpacesMorphism (x : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    GeometricMorphism.{u, u + 1} (vertexCarrier x.1) spaces.{u} :=
  castTarget (exists_geometricMorphism_pushforward_eq (overSpacesEdge x)).choose
    vertexCarrier_spacesRTopVertex

/-- The pushforward of `overSpacesMorphism x` is the functor of the edge `overSpacesEdge x`. -/
theorem overSpacesMorphism_pushforward (x : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    (overSpacesMorphism x).pushforward =
      edgePushforward (overSpacesEdge x) ≫ eqToHom vertexCarrier_spacesRTopVertex := by
  rw [overSpacesMorphism, castTarget_pushforward,
    (exists_geometricMorphism_pushforward_eq (overSpacesEdge x)).choose_spec]

/-! ### The shape functor on `hRTop` -/

/-- **HTT Remark 7.1.6.5, on all of `RTop`.** The shape functor from the homotopy category of
`RTop` to the homotopy category of `Pro(𝒮)`, with the geometric morphisms to `𝒮` given by the
section `rTopOverSpacesSection` of `RTop_{/𝒮} ⟶ RTop`. -/
@[expose] def shapeFunctorRTop :
    (rTop.{u} : SSet.{u + 2}).HomotopyCategory ⥤ (proSpaces.{u} : SSet.{u + 1}).HomotopyCategory :=
  shapeFunctor (𝟙 _) overSpacesMorphism

/-- `shapeFunctorRTop` sends a vertex to the shape computed with `overSpacesMorphism`. -/
theorem shapeFunctorRTop_obj_mk (x : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    shapeFunctorRTop.obj (HomotopyCategory.mk x) =
      HomotopyCategory.mk (toposShape (overSpacesMorphism x)) :=
  rfl

/-- **HTT Remark 7.1.6.6, on homotopy categories.** `shapeFunctorRTop` agrees, up to the natural
isomorphism given by `shapeIso`, with the shape functor for any choice of geometric morphisms to
`𝒮`. -/
def shapeFunctorRTopIso
    (Q : ∀ v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌,
      GeometricMorphism.{u, u + 1} (vertexCarrier v.1) spaces.{u}) :
    shapeFunctorRTop.{u} ≅ shapeFunctor (𝟙 _) Q :=
  shapeFunctorIso (𝟙 _) overSpacesMorphism Q

/-- `shapeFunctorRTop` sends an edge to the morphism of shapes of any geometric morphism whose
pushforward is homotopic to the functor of the edge. -/
theorem shapeFunctorRTop_map_homMk {x y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge x y)
    (p : GeometricMorphism.{u, u + 1} (vertexCarrier x.1) (vertexCarrier y.1))
    (hp : AreHomotopic p.pushforward (edgePushforward e)) :
    shapeFunctorRTop.map (HomotopyCategory.homMk e) =
      shapeMap p (overSpacesMorphism y) (overSpacesMorphism x) :=
  shapeFunctor_map_homMk (𝟙 _) overSpacesMorphism e p hp

/-- An edge of `rTop` goes to an isomorphism of shapes if and only if its geometric morphism is a
shape equivalence. -/
theorem isIso_shapeFunctorRTop_map_homMk_iff {x y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (e : Edge x y) (p : GeometricMorphism.{u, u + 1} (vertexCarrier x.1) (vertexCarrier y.1))
    (hp : AreHomotopic p.pushforward (edgePushforward e))
    (q : GeometricMorphism.{u, u + 1} (vertexCarrier y.1) spaces.{u}) :
    IsIso (shapeFunctorRTop.map (HomotopyCategory.homMk e)) ↔ IsShapeEquivalence p q :=
  isIso_shapeFunctor_map_homMk_iff (𝟙 _) overSpacesMorphism e p hp q

private theorem nonempty_toposShape_iso_of_eq {X Y : SSet.{u + 1}} (h : Y = X)
    (q' : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    Nonempty (HomotopyCategory.mk (toposShape q') ≅ HomotopyCategory.mk (toposShape q)) := by
  subst h
  exact ⟨shapeIso q' q⟩

/-- `shapeFunctorRTop` sends the vertex of an ∞-topos `X` to the shape of `X`, computed with any
geometric morphism `q` from `X` to `𝒮`. -/
theorem nonempty_shapeFunctorRTop_obj_iso {X : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    Nonempty (shapeFunctorRTop.obj (HomotopyCategory.mk (toposVertex q.sourceTopos)) ≅
      HomotopyCategory.mk (toposShape q)) :=
  nonempty_toposShape_iso_of_eq (vertexCarrier_toposVertex_eq q.sourceTopos) _ q

/-- **HTT Proposition 6.3.4.1 for `toposesOverSpaces`.** Every ∞-topos admits a geometric morphism
to `𝒮`, so the subcomplex `toposesOverSpaces` is all of `rTop`. -/
theorem toposesOverSpaces_eq_top : toposesOverSpaces.{u} = ⊤ := by
  ext n σ
  refine ⟨fun _ ↦ by simp, fun _ i ↦ ?_⟩
  exact (isInfinityTopos_of_mem_rTop _).nonempty_geometricMorphism_to_spaces

end

end HigherToposTheory.ToposShape
