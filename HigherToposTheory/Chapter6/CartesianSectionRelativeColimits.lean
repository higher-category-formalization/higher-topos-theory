module

public import HigherToposTheory.Chapter4.RelativeColimitMappingFibers
public import HigherToposTheory.Chapter3.CartesianClassifierLimitSections
public import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter1.SimplicialJoinStructure
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Cartesian sections over a colimit cone

HTT Lemma 6.3.3.6 (April 2017, printed pp. 607–608): let `p : X ⟶ K ⋆ Δ⁰` be a Cartesian
fibration classified by a colimit diagram `K ⋆ Δ⁰ ⟶ Cat∞ᵒᵖ`, and let `s` be a Cartesian section
of `p`. Then `s` is a `p`-colimit diagram.

This module proves the parts of the printed proof other than one step, and states 6.3.3.6 for a
quasicategory `K` with that step as an explicit hypothesis. The step itself is proved in
`HigherToposTheory.Chapter6.CartesianSectionColimitComparison`
(`cartesianSectionMappingComparison` and `cartesianSectionMappingComparisonAt`), and
`HigherToposTheory.Chapter6.CartesianSectionColimitBaseChange` states 6.3.3.6 for an arbitrary
simplicial set `K` without the hypothesis (`isPRelativeColimitDiagram_of_isCartesianSection`).

* **The base fibers.** Over the cone point, restriction of strict fibers from the undercategory
  of the identity of `K ⋆ Δ⁰` to that of the cone inclusion `K ⟶ K ⋆ Δ⁰` is a trivial Kan
  fibration, since both fibers are terminal
  (`trivialKanFibrations_coneIdentityFiberRestrict`). Over a vertex of `K` the fiber has no vertex
  (`isEmpty_coneIdentityFiber`). Both use `simplicialJoin_hom_rightCone_ext`: a map
  `A ⋆ T ⟶ K ⋆ Δ⁰` sending `T` to the cone point is determined by its restriction to `A`.
* **Unwinding the definitions.** For an inner fibration `p : X ⟶ K ⋆ Δ⁰` of quasicategories
  and a section `s`, `s` is a `p`-colimit diagram exactly when, at every vertex `x` over the
  cone point, the comparison `Map_X(s(∞), x) ⟶ Map_{Fun(K, X)}(s|_K, δ x)` of HTT Lemma 4.2.4.3
  is a homotopy equivalence (`isPRelativeColimitDiagram_coneSection_iff`). This uses the relative
  mapping-space criterion
  `isPRelativeColimitDiagram_iff_colimitMappingSpaceComposition_of_baseFibers`.
* **Cartesian transport along the cone** (`exists_cartesianConeSection_value`). Every vertex `x`
  over the cone point is the value at the cone point of a Cartesian section `g`, since evaluation
  at the cone point is a trivial Kan fibration on Cartesian sections.
* **HTT Lemma 6.3.3.6 given the comparison step**
  (`isPRelativeColimitDiagram_of_isCartesianSection_of_comparison`, and
  `isPRelativeColimitDiagram_of_isCartesianSection_of_comparison_of_restriction` with the
  restriction of Cartesian sections as the hypothesis). HTT Proposition 3.3.3.1
  makes the restriction `C̄ ⟶ C` from Cartesian sections over `K ⋆ Δ⁰` to Cartesian sections over
  `K` a categorical equivalence, hence fully faithful on right mapping spaces. The remaining step
  of the printed proof is isolated as `CartesianSectionMappingComparison`, stated for any
  Cartesian section `g` with value `x` at the cone point. It is the commutative square in `H`
  relating the comparison of the second item to the restriction of mapping spaces of Cartesian
  sections, whose vertical maps are equivalences by HTT Proposition 2.4.4.2 applied to the
  `p`-Cartesian transformation `g ⟶ δ x`. It and its weaker form
  `CartesianSectionMappingComparisonAt` are proved in
  `HigherToposTheory.Chapter6.CartesianSectionColimitComparison`.

The printed statement allows `K` to be an arbitrary simplicial set and reduces to a
quasicategory by HTT Corollary 3.3.1.2. Only the quasicategory case is stated here; the
reduction is carried out in `HigherToposTheory.Chapter6.CartesianSectionColimitBaseChange`.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite
open LeanFormalizations.Quasicategories
  (stdSimplex_hom_ext_on_vertices HasSimplicialHomotopyInverse)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

local notation "P" => (Δ[0] : SSet)

section ConeIdentity

open LeanFormalizations.Quasicategories (color endpoint color_ext pure_left pure_right inl_color
  inr_color pre_endpoint endpoints_ne)

private theorem color_inl_app (A T : SSet.{u}) (a : A _⦋0⦌) :
    (color A T).app (op ⦋0⦌)
        ((LeanFormalizations.Quasicategories.simplicialJoinInl A T).app (op ⦋0⦌) a) =
      SSet.stdSimplex.obj₀Equiv.symm 0 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (inl_color A T) (op ⦋0⦌)) a

private theorem color_inr_app (A T : SSet.{u}) (t : T _⦋0⦌) :
    (color A T).app (op ⦋0⦌)
        ((LeanFormalizations.Quasicategories.simplicialJoinInr A T).app (op ⦋0⦌) t) =
      SSet.stdSimplex.obj₀Equiv.symm 1 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (inr_color A T) (op ⦋0⦌)) t

local notation "sJoin" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "sInl" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "sInr" => LeanFormalizations.Quasicategories.simplicialJoinInr

private theorem sJoin_vertex_mem_range (A T : SSet.{u}) (z : (sJoin A T) _⦋0⦌) :
    z ∈ Set.range ((sInl A T).app (op ⦋0⦌)) ∨ z ∈ Set.range ((sInr A T).app (op ⦋0⦌)) :=
  simplicialJoin_vertex_mem_range A T z

private theorem sJoin_hom_rightCone_ext {A T K : SSet.{u}} {g g' : sJoin A T ⟶ sJoin K P}
    (hl : sInl A T ≫ g = sInl A T ≫ g')
    (hr : sInr A T ≫ g = SSet.stdSimplex.isTerminalObj₀.from T ≫ sInr K P)
    (hr' : sInr A T ≫ g' = SSet.stdSimplex.isTerminalObj₀.from T ≫ sInr K P) : g = g' := by
  have hc : g ≫ color K P = g' ≫ color K P := by
    apply stdSimplex_hom_ext_on_vertices
    intro z
    rcases sJoin_vertex_mem_range A T z with ⟨a, rfl⟩ | ⟨t, rfl⟩
    · have := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) a
      change (color K P).app _ (g.app _ ((sInl A T).app _ a)) =
        (color K P).app _ (g'.app _ ((sInl A T).app _ a))
      exact congrArg _ this
    · have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋0⦌)) t
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hr' (op ⦋0⦌)) t
      change (color K P).app _ (g.app _ ((sInr A T).app _ t)) =
        (color K P).app _ (g'.app _ ((sInr A T).app _ t))
      exact congrArg _ (h1.trans h2.symm)
  refine color_ext g g' hc ?_
  intro k a i hi
  fin_cases i
  · -- `a` lies in the left block of `A ⋆ T`.
    have ha : a ≫ color A T = endpoint Δ[k] 0 := by
      apply stdSimplex_hom_ext_on_vertices
      intro v
      rcases sJoin_vertex_mem_range A T (a.app (op ⦋0⦌) v) with ⟨b, hb⟩ | ⟨t, ht⟩
      · change (color A T).app _ (a.app _ v) = _
        rw [← hb, color_inl_app]
        rfl
      · exfalso
        have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app hi (op ⦋0⦌)) v
        have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hr' (op ⦋0⦌)) t
        change (color K P).app _ (g'.app _ (a.app _ v)) = SSet.stdSimplex.obj₀Equiv.symm 0 at h0
        rw [← ht] at h0
        change g'.app _ ((sInr A T).app _ t) =
          (sInr K P).app _ ((SSet.stdSimplex.isTerminalObj₀.from T).app _ t) at h2
        rw [h2, color_inr_app] at h0
        exact Fin.zero_ne_one (SSet.stdSimplex.obj₀Equiv.symm.injective h0).symm
    obtain ⟨b, rfl⟩ := pure_left a ha
    rw [Category.assoc, Category.assoc, hl]
  · have hi' : a ≫ g ≫ color K P = endpoint Δ[k] 1 := by rw [hc]; exact hi
    obtain ⟨y, hy⟩ := pure_right (a ≫ g) (by rw [Category.assoc]; exact hi')
    obtain ⟨y', hy'⟩ := pure_right (a ≫ g') (by rw [Category.assoc]; exact hi)
    rw [hy, hy', SSet.stdSimplex.isTerminalObj₀.hom_ext y y']

/-- Maps from a join `A ⋆ T` to a right cone `K ⋆ Δ⁰` that send `T` to the cone point are
determined by their restriction to `A`. -/
theorem simplicialJoin_hom_rightCone_ext {A T K : SSet.{u}}
    {g g' : simplicialJoin A T ⟶ simplicialJoin K P}
    (hl : simplicialJoinInl A T ≫ g = simplicialJoinInl A T ≫ g')
    (hr : simplicialJoinInr A T ≫ g =
      SSet.stdSimplex.isTerminalObj₀.from T ≫ simplicialJoinInr K P)
    (hr' : simplicialJoinInr A T ≫ g' =
      SSet.stdSimplex.isTerminalObj₀.from T ≫ simplicialJoinInr K P) : g = g' :=
  sJoin_hom_rightCone_ext hl hr hr'

/-- A map `Δ⁰ ⋆ Δ⁰ ⟶ Δ¹` cannot send the first vertex to `1` and the second to `0`. -/
private theorem not_joinPoint_hom_decreasing (φ : simplicialJoin P P ⟶ (Δ[1] : SSet.{u}))
    (h₀ : simplicialJoinInl P P ≫ φ = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
    (h₁ : simplicialJoinInr P P ≫ φ = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) : False := by
  let ψ : (Δ[1] : SSet.{u}) ⟶ Δ[1] := (simplicialJoinStdIso 0 0).inv ≫ φ
  let f : ⦋1⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.fullyFaithful.preimage ψ
  have hf : SSet.stdSimplex.map f = ψ := SSet.stdSimplex.fullyFaithful.map_preimage ψ
  have e₀ : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ ≫ f) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
    rw [Functor.map_comp, hf, ← simplicialJoinStdIso_inl, Category.assoc,
      Iso.hom_inv_id_assoc, h₀]
  have e₁ : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ ≫ f) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
    rw [Functor.map_comp, hf, ← simplicialJoinStdIso_inr, Category.assoc,
      Iso.hom_inv_id_assoc, h₁]
  have v₀ := congrArg (fun m ↦ SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv m)) e₀
  have v₁ := congrArg (fun m ↦ SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv m)) e₁
  simp only [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at v₀ v₁
  rw [SSet.yonedaEquiv_map] at v₀ v₁
  change f.toOrderHom ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌).toOrderHom 0) = 1 at v₀
  change f.toOrderHom ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).toOrderHom 0) = 0 at v₁
  have hmono := f.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  have a0 : (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌).toOrderHom 0 = (0 : Fin 2) := by decide
  have a1 : (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).toOrderHom 0 = (1 : Fin 2) := by decide
  rw [a0] at v₀
  rw [a1] at v₁
  rw [v₀, v₁] at hmono
  exact absurd hmono (by decide)

/-- The strict fiber over the cone point of the undercategory of `q : A ⟶ K ⋆ Δ⁰` is terminal,
provided `q` extends over every join `A ⋆ T` sending `T` to the cone point. -/
def isTerminalUndercategoryFiberConePoint {A K : SSet.{u}} (q : A ⟶ simplicialJoin K P)
    (ext : ∀ T : SSet.{u}, {g : simplicialJoin A T ⟶ simplicialJoin K P //
      simplicialJoinInl A T ≫ g = q ∧
        simplicialJoinInr A T ≫ g =
          SSet.stdSimplex.isTerminalObj₀.from T ≫ simplicialJoinInr K P}) :
    IsTerminal (simplicialUndercategoryFiber q (simplicialJoinInr K P)) := by
  refine IsTerminal.ofUniqueHom (fun T ↦ pullback.lift
    ((simplicialUndercategoryHomEquiv q T).symm ⟨(ext T).1, (ext T).2.1⟩)
    (SSet.stdSimplex.isTerminalObj₀.from T) (by
      rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      exact (ext T).2.2)) (fun T m ↦ ?_)
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    apply (simplicialUndercategoryHomEquiv q T).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    apply simplicialJoin_hom_rightCone_ext
    · rw [(simplicialUndercategoryHomEquiv q T (m ≫ pullback.fst _ _)).2, (ext T).2.1]
    · rw [← simplicialUndercategoryProjection_homEquiv, Category.assoc, pullback.condition,
        ← Category.assoc]
      exact congrArg (· ≫ simplicialJoinInr K P) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    · exact (ext T).2.2
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The extension of the cone inclusion `K ⟶ K ⋆ Δ⁰` over `K ⋆ T` collapsing `T` to the
cone point. -/
def coneInclusionPointExtension (K T : SSet.{u}) :
    {g : simplicialJoin K T ⟶ simplicialJoin K P //
      simplicialJoinInl K T ≫ g = simplicialJoinInl K P ≫ 𝟙 _ ∧
        simplicialJoinInr K T ≫ g =
          SSet.stdSimplex.isTerminalObj₀.from T ≫ simplicialJoinInr K P} :=
  ⟨simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.stdSimplex.isTerminalObj₀.from T), by
    rw [simplicialJoinInl_naturality, Category.id_comp, Category.comp_id],
    simplicialJoinInr_naturality _ _⟩

local notation "sMap" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map

private abbrev sFold (K T : SSet.{u}) : sJoin (sJoin K P) T ⟶ sJoin K P :=
  (LeanFormalizations.Quasicategories.simplicialJoinAssociator K P T).hom ≫
    sMap (𝟙 K ×ₘ SSet.stdSimplex.isTerminalObj₀.from (sJoin P T))

private theorem sFold_inl (K T : SSet.{u}) : sInl (sJoin K P) T ≫ sFold K T = 𝟙 _ := by
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator,
    ← Functor.map_comp, prod_comp, Category.id_comp,
    SSet.stdSimplex.isTerminalObj₀.hom_ext (sInl P T ≫ _) (𝟙 P), ← prod_id]
  exact LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id _

private theorem sFold_inr (K T : SSet.{u}) :
    sInr (sJoin K P) T ≫ sFold K T = SSet.stdSimplex.isTerminalObj₀.from T ≫ sInr K P := by
  rw [← show sInr P T ≫ sMap (sInr K P ×ₘ 𝟙 T) = sInr (sJoin K P) T from by
    rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]]
  rw [Category.assoc, ← Category.assoc (sMap _),
    LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator,
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, ← Category.assoc]
  exact congrArg (· ≫ sInr K P) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The extension of the identity of `K ⋆ Δ⁰` over `(K ⋆ Δ⁰) ⋆ T` collapsing `T` to the
cone point. -/
def coneIdentityPointExtension (K T : SSet.{u}) :
    {g : simplicialJoin (simplicialJoin K P) T ⟶ simplicialJoin K P //
      simplicialJoinInl (simplicialJoin K P) T ≫ g = 𝟙 _ ∧
        simplicialJoinInr (simplicialJoin K P) T ≫ g =
          SSet.stdSimplex.isTerminalObj₀.from T ≫ simplicialJoinInr K P} :=
  ⟨sFold K T, sFold_inl K T, sFold_inr K T⟩

/-- Over the cone point, restriction of strict undercategory fibers from the identity of
`K ⋆ Δ⁰` to the cone inclusion `K ⟶ K ⋆ Δ⁰` is a trivial Kan fibration: both fibers are
terminal. -/
theorem trivialKanFibrations_coneIdentityFiberRestrict (K : SSet.{u}) :
    trivialKanFibrations (simplicialUndercategoryFiberRestrict (𝟙 (simplicialJoin K P))
      (simplicialJoinInl K P) (simplicialJoinInr K P)) := by
  let h₁ := isTerminalUndercategoryFiberConePoint (𝟙 (simplicialJoin K P))
    (coneIdentityPointExtension K)
  let h₂ := isTerminalUndercategoryFiberConePoint (simplicialJoinInl K P ≫ 𝟙 _)
    (coneInclusionPointExtension K)
  have : IsIso (simplicialUndercategoryFiberRestrict (𝟙 (simplicialJoin K P))
      (simplicialJoinInl K P) (simplicialJoinInr K P)) := by
    rw [show simplicialUndercategoryFiberRestrict (𝟙 (simplicialJoin K P))
        (simplicialJoinInl K P) (simplicialJoinInr K P) = (h₁.uniqueUpToIso h₂).hom from
      h₂.hom_ext _ _]
    infer_instance
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact MorphismProperty.of_isIso _ _

/-- Over a vertex of `K`, the strict fiber of the undercategory of the identity of `K ⋆ Δ⁰`
has no vertex: there is no edge from the cone point back into `K`. -/
theorem isEmpty_coneIdentityFiber (K : SSet.{u}) (k : K _⦋0⦌) :
    IsEmpty ((simplicialUndercategoryFiber (𝟙 (simplicialJoin K P))
      (SSet.const ((simplicialJoinInl K P).app (op ⦋0⦌) k))) _⦋0⦌) := by
  refine ⟨fun v ↦ ?_⟩
  let m := SSet.yonedaEquiv.symm v
  let g := (simplicialUndercategoryHomEquiv (𝟙 (simplicialJoin K P)) P
    (m ≫ pullback.fst _ _)).1
  have hl : simplicialJoinInl (simplicialJoin K P) P ≫ g = 𝟙 _ :=
    (simplicialUndercategoryHomEquiv (𝟙 (simplicialJoin K P)) P (m ≫ pullback.fst _ _)).2
  have hr : simplicialJoinInr (simplicialJoin K P) P ≫ g =
      SSet.const ((simplicialJoinInl K P).app (op ⦋0⦌) k) := by
    rw [← simplicialUndercategoryProjection_homEquiv, Category.assoc, pullback.condition]
    rfl
  let c : simplicialJoin K P ⟶ (Δ[1] : SSet.{u}) :=
    LeanFormalizations.Quasicategories.simplicialJoinColor K P
  let φ := simplicialJoinBifunctor.map (simplicialJoinInr K P ×ₘ 𝟙 P) ≫ g ≫ c
  refine not_joinPoint_hom_decreasing φ ?_ ?_
  · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      show simplicialJoinInl (simplicialJoin K P) P ≫ g ≫ c = c by
        rw [← Category.assoc, hl, Category.id_comp]]
    change sInr K P ≫ c = _
    rw [LeanFormalizations.Quasicategories.simplicialJoinInr_color, SSet.stdSimplex.δ_zero_eq_const,
      SSet.comp_const]
  · rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, ← Category.assoc, hr,
      SSet.const_comp]
    have := ConcreteCategory.congr_hom (NatTrans.congr_app
      (LeanFormalizations.Quasicategories.simplicialJoinInl_color K P) (op ⦋0⦌)) k
    change c.app _ ((sInl K P).app _ k) = _ at this
    change SSet.const (c.app _ ((sInl K P).app _ k)) = _
    rw [this, SSet.stdSimplex.δ_one_eq_const]
    rfl

end ConeIdentity

section ConeSections

/-- The base fibers in the relative mapping-space criterion for a section `s̄` of a map
`p : X ⟶ K ⋆ Δ⁰`. Over the cone point the base restriction is a trivial Kan fibration; over a
vertex of `K` the base fiber of `(K ⋆ Δ⁰)_{s̄/}` has no vertex. This is the input `hbase` of
`isPRelativeColimitDiagram_iff_colimitMappingSpaceComposition_of_baseFibers`. -/
theorem coneSection_baseFibers {K X : SSet.{u}} (p : X ⟶ simplicialJoin K P)
    (sbar : simplicialJoin K P ⟶ X) (hs : sbar ≫ p = 𝟙 _) (y : X _⦋0⦌) :
    trivialKanFibrations (simplicialUndercategoryFiberRestrict (sbar ≫ p)
        (simplicialJoinInl K Δ[0]) (SSet.const y ≫ p)) ∨
      IsEmpty ((simplicialUndercategoryFiber (sbar ≫ p) (SSet.const y ≫ p)) _⦋0⦌) := by
  rw [hs, SSet.const_comp]
  rcases simplicialJoin_vertex_mem_range K P (p.app _ y) with ⟨k, hk⟩ | ⟨t, ht⟩
  · right
    rw [← hk]
    exact isEmpty_coneIdentityFiber K k
  · left
    have : SSet.const (p.app _ y) = simplicialJoinInr K P := by
      rw [← ht, ← SSet.const_comp, SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.const t) (𝟙 _),
        Category.id_comp]
    rw [this]
    exact trivialKanFibrations_coneIdentityFiberRestrict K

/-- **The unwinding step of HTT Lemma 6.3.3.6.** Let `p : X ⟶ K ⋆ Δ⁰` be an inner fibration of
quasicategories and `s̄` a section of `p`. Then `s̄` is a `p`-colimit diagram exactly when, for
every vertex `x` of `X` over the cone point, the comparison
`Map_X(s̄(∞), x) ⟶ Map_{Fun(K, X)}(s̄|_K, δ x)` of HTT Lemma 4.2.4.3 is a homotopy equivalence. -/
theorem isPRelativeColimitDiagram_coneSection_iff {K X : SSet.{u}} [K.Quasicategory]
    [X.Quasicategory] (p : X ⟶ simplicialJoin K P) [SSet.InnerFibration p]
    (sbar : simplicialJoin K P ⟶ X) (hs : sbar ≫ p = 𝟙 _) :
    IsPRelativeColimitDiagram p sbar ↔
      ∀ x : X _⦋0⦌, p.app (op ⦋0⦌) x = SSet.yonedaEquiv (simplicialJoinInr K P) →
        HasSimplicialHomotopyInverse (colimitMappingSpaceComposition sbar x) := by
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : (simplicialJoin K P).Quasicategory := quasicategory_simplicialJoin K P
  rw [isPRelativeColimitDiagram_iff_colimitMappingSpaceComposition_of_baseFibers p sbar
    (coneSection_baseFibers p sbar hs)]
  constructor
  · intro H x hx
    refine H x ?_
    rw [hs, SSet.const_comp, hx, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    exact trivialKanFibrations_coneIdentityFiberRestrict K
  · intro H x hx
    rcases simplicialJoin_vertex_mem_range K P (p.app _ x) with ⟨k, hk⟩ | ⟨t, ht⟩
    · have he : IsEmpty ((simplicialUndercategoryFiber (sbar ≫ p) (SSet.const x ≫ p)) _⦋0⦌) := by
        rw [hs, SSet.const_comp, ← hk]
        exact isEmpty_coneIdentityFiber K k
      exact (hasSimplicialHomotopyInverse_relativeColimitFiberComparison_iff_mappingSpace
        p sbar x hx).1
        (hasSimplicialHomotopyInverse_relativeColimitFiberComparison_of_isEmpty p sbar _ he)
    · refine H x ?_
      rw [← ht]
      have : (simplicialJoinInr K P).app (op ⦋0⦌) t = SSet.yonedaEquiv (simplicialJoinInr K P) := by
        rw [show t = SSet.yonedaEquiv (𝟙 _) from
          SSet.stdSimplex.obj₀Equiv.injective
            ((Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm)]
        rfl
      exact this

end ConeSections

section Printed

/-- The marked fibration `X♮ ⟶ (K ⋆ Δ⁰)♯` of a Cartesian fibration over a right cone. -/
abbrev coneNaturalFibration {K X : SSet.{u}} (p : X ⟶ simplicialRightCone K)
    (hp : IsCartesianFibration p) : MarkedSSetOver (simplicialRightCone K) :=
  Over.mk (MarkedSSet.naturalHom p hp)

/-- A section `s` of `p` carrying every edge to a `p`-Cartesian edge, as a map
`(K ⋆ Δ⁰)♯ ⟶ X♮` over `(K ⋆ Δ⁰)♯`, i.e. a vertex of the ∞-category of Cartesian sections. -/
@[expose] def cartesianConeSection {K X : SSet.{u}} (p : X ⟶ simplicialRightCone K)
    (hp : IsCartesianFibration p) (s : simplicialRightCone K ⟶ X) (hs : s ≫ p = 𝟙 _)
    (hcart : ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K, IsCartesianEdge p (e ≫ s)) :
    MarkedSSet.sharpDiagram (𝟙 (simplicialRightCone K)) ⟶ coneNaturalFibration p hp :=
  Over.homMk ⟨s, fun {e} _ ↦ hcart e⟩ (by
    apply MarkedSSet.Hom.ext
    exact hs.trans (congrArg MarkedSSet.Hom.hom (MarkedSSet.sharp.map_id _)).symm)

/-- The restriction `C̄ ⟶ C` of HTT Lemma 6.3.3.6 from Cartesian sections over `K ⋆ Δ⁰` to
Cartesian sections over `K`, i.e. `Map♭_{K▷}((K▷)♯, X♮) ⟶ Map♭_{K▷}(K♯, X♮)`. -/
abbrev cartesianConeSectionRestriction {K X : SSet.{u}} (p : X ⟶ simplicialRightCone K)
    (hp : IsCartesianFibration p) :=
  MarkedSSet.flatMapOverPrecomp
    (MarkedSSet.sharpDiagramRestriction (simplicialRightConeDiagram.app K) (𝟙 _))
    (coneNaturalFibration p hp)

/-- The vertex of `C̄` given by a Cartesian section. -/
abbrev cartesianConeSectionVertex {K X : SSet.{u}} (p : X ⟶ simplicialRightCone K)
    (hp : IsCartesianFibration p) (s : simplicialRightCone K ⟶ X) (hs : s ≫ p = 𝟙 _)
    (hcart : ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K, IsCartesianEdge p (e ≫ s)) :
    (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (𝟙 (simplicialRightCone K)))
      (coneNaturalFibration p hp) : SSet.{u}) _⦋0⦌ :=
  SSet.yonedaEquiv (MarkedSSet.flatMapOverVertexEquiv _ _ (cartesianConeSection p hp s hs hcart))

/-- A vertex `x` of `X` over the cone point, as a map `{∞}♯ ⟶ X♮` over `(K ⋆ Δ⁰)♯`. -/
@[expose] def coneVertexSection {K X : SSet.{u}} (p : X ⟶ simplicialRightCone K)
    (hp : IsCartesianFibration p) (x : X _⦋0⦌)
    (hx : p.app (op ⦋0⦌) x = simplicialRightConeVertex K) :
    MarkedSSet.sharpDiagram (rightConePointMap K) ⟶ coneNaturalFibration p hp :=
  Over.homMk ⟨SSet.const x, fun {e} _ ↦ by
    change e ≫ (SSet.const x : _ ⟶ X) ∈ (MarkedSSet.natural p hp).marked
    rw [SSet.comp_const]
    exact (MarkedSSet.natural p hp).const_mem x⟩ (by
    apply MarkedSSet.Hom.ext
    change SSet.const x ≫ p = SSet.const (simplicialRightConeVertex K)
    rw [SSet.const_comp, hx])

/-- The vertex of `Map♭_{K▷}({∞}♯, X♮)` given by a vertex `x` of `X` over the cone point. -/
abbrev coneVertexSectionVertex {K X : SSet.{u}} (p : X ⟶ simplicialRightCone K)
    (hp : IsCartesianFibration p) (x : X _⦋0⦌)
    (hx : p.app (op ⦋0⦌) x = simplicialRightConeVertex K) :
    (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (rightConePointMap K))
      (coneNaturalFibration p hp) : SSet.{u}) _⦋0⦌ :=
  SSet.yonedaEquiv (MarkedSSet.flatMapOverVertexEquiv _ _ (coneVertexSection p hp x hx))

/-- **Cartesian transport along the cone.** Every vertex `x` of `X` over the cone point is the
value at the cone point of a Cartesian section `g` of `p`: evaluation at the cone point
`C̄ ⟶ Map♭_{K▷}({∞}♯, X♮)` is a trivial Kan fibration, because `{∞}♯ ⟶ (K ⋆ Δ⁰)♯` is marked
anodyne. In the printed proof of HTT Lemma 6.3.3.6 this `g` is the source of the `p`-Cartesian
transformation `α : g ⟶ δ x`. -/
theorem exists_cartesianConeSection_value {K X : SSet.{u}} (p : X ⟶ simplicialRightCone K)
    (hp : IsCartesianFibration p) (x : X _⦋0⦌)
    (hx : p.app (op ⦋0⦌) x = simplicialRightConeVertex K) :
    ∃ g : (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (𝟙 (simplicialRightCone K)))
      (coneNaturalFibration p hp) : SSet.{u}) _⦋0⦌,
      (MarkedSSet.flatMapOverPrecomp (rightConePointSection K) (coneNaturalFibration p hp)).app
        (op ⦋0⦌) g = coneVertexSectionVertex p hp x hx := by
  obtain ⟨t, ht⟩ := exists_section_of_trivialKanFibrations
    (MarkedSSet.trivialKanFibrations_flatMapOverPrecomp (rightConePointSection K)
      (markedAnodyne_rightConePointSection K)
      (Y := coneNaturalFibration p hp) (MarkedSSet.rlp_markedAnodyne_naturalHom hp))
  refine ⟨t.app (op ⦋0⦌) (coneVertexSectionVertex p hp x hx), ?_⟩
  exact congrArg (fun f ↦ f.app (op ⦋0⦌) (coneVertexSectionVertex p hp x hx)) ht

/-- **The comparison step of the printed proof of HTT Lemma 6.3.3.6.** It is proved as
`cartesianSectionMappingComparison` in
`HigherToposTheory.Chapter6.CartesianSectionColimitComparison`. Let `x` be a vertex of `X` over
the cone point and let `g` be a Cartesian section of
`p` with value `x` at the cone point (one exists by `exists_cartesianConeSection_value`). Then
the comparison `θ : Map_X(s̄(∞), x) ⟶ Map_{Fun(K, X)}(s, δ x)` is a homotopy equivalence
whenever the restriction `θ₀ : Map_{C̄}(s̄, g) ⟶ Map_C(s, g|_K)` of mapping spaces of Cartesian
sections is one. In the printed proof this is the commutative square in `H` whose vertical
maps are composition with the `p`-Cartesian transformation `α : g ⟶ δ x` given by `g` on the
edges to the cone point; HTT Proposition 2.4.4.2 makes them equivalences. -/
@[expose] def CartesianSectionMappingComparison : Prop :=
  ∀ {K X : SSet.{u}} [K.Quasicategory] [X.Quasicategory] (p : X ⟶ simplicialRightCone K)
    (hp : IsCartesianFibration p) (s : simplicialRightCone K ⟶ X) (hs : s ≫ p = 𝟙 _)
    (hcart : ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K, IsCartesianEdge p (e ≫ s))
    (x : X _⦋0⦌) (hx : p.app (op ⦋0⦌) x = simplicialRightConeVertex K)
    (g : (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (𝟙 (simplicialRightCone K)))
      (coneNaturalFibration p hp) : SSet.{u}) _⦋0⦌),
    (MarkedSSet.flatMapOverPrecomp (rightConePointSection K) (coneNaturalFibration p hp)).app
        (op ⦋0⦌) g = coneVertexSectionVertex p hp x hx →
      HasSimplicialHomotopyInverse (rightMappingSpaceMap (cartesianConeSectionRestriction p hp)
          (cartesianConeSectionVertex p hp s hs hcart) g) →
        HasSimplicialHomotopyInverse (colimitMappingSpaceComposition s x)

/-- **The comparison step of HTT Lemma 6.3.3.6 for one transport.** A weaker form of
`CartesianSectionMappingComparison`: for every vertex `x` of `X` over the cone point, *some*
Cartesian section `g` with value `x` at the cone point makes the comparison `θ` a homotopy
equivalence whenever the restriction `θ₀ : Map_{C̄}(s̄, g) ⟶ Map_C(s, g|_K)` is one.
`cartesianSectionMappingComparisonAt_of_comparison` derives it from
`CartesianSectionMappingComparison` and `exists_cartesianConeSection_value`. -/
@[expose] def CartesianSectionMappingComparisonAt : Prop :=
  ∀ {K X : SSet.{u}} [K.Quasicategory] [X.Quasicategory] (p : X ⟶ simplicialRightCone K)
    (hp : IsCartesianFibration p) (s : simplicialRightCone K ⟶ X) (hs : s ≫ p = 𝟙 _)
    (hcart : ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K, IsCartesianEdge p (e ≫ s))
    (x : X _⦋0⦌) (hx : p.app (op ⦋0⦌) x = simplicialRightConeVertex K),
    ∃ g : (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (𝟙 (simplicialRightCone K)))
      (coneNaturalFibration p hp) : SSet.{u}) _⦋0⦌,
      (MarkedSSet.flatMapOverPrecomp (rightConePointSection K) (coneNaturalFibration p hp)).app
          (op ⦋0⦌) g = coneVertexSectionVertex p hp x hx ∧
        (HasSimplicialHomotopyInverse (rightMappingSpaceMap (cartesianConeSectionRestriction p hp)
            (cartesianConeSectionVertex p hp s hs hcart) g) →
          HasSimplicialHomotopyInverse (colimitMappingSpaceComposition s x))

/-- The comparison step for every transport implies it for one transport. -/
theorem cartesianSectionMappingComparisonAt_of_comparison
    (H : CartesianSectionMappingComparison.{u}) : CartesianSectionMappingComparisonAt.{u} := by
  intro K X _ _ p hp s hs hcart x hx
  obtain ⟨g, hg⟩ := exists_cartesianConeSection_value p hp x hx
  exact ⟨g, hg, H p hp s hs hcart x hx g hg⟩

/-- **The reduction step of HTT Lemma 6.3.3.6, for a quasicategory `K`.** Let
`p : X ⟶ K ⋆ Δ⁰` be a Cartesian fibration whose restriction `C̄ ⟶ C` of Cartesian sections
(`cartesianConeSectionRestriction`) is a categorical equivalence, and let `s` be a Cartesian
section of `p`. Assuming `CartesianSectionMappingComparisonAt`, `s` is a `p`-colimit diagram.

The proof follows the printed proof. The restriction `C̄ ⟶ C` is fully faithful, so `θ₀` is an
equivalence for every pair of Cartesian sections. For each vertex `x` over the cone point,
the comparison step supplies a Cartesian section `g` with value `x` at the cone point
(`exists_cartesianConeSection_value` is the transport) and makes `θ` an equivalence, and
`isPRelativeColimitDiagram_coneSection_iff` concludes. -/
theorem isPRelativeColimitDiagram_of_isCartesianSection_of_comparison_of_restriction
    (H : CartesianSectionMappingComparisonAt.{u}) {K X : SSet.{u}} [K.Quasicategory]
    (p : X ⟶ simplicialRightCone K) (hp : IsCartesianFibration p)
    (he : SSet.categoricalEquivalences (cartesianConeSectionRestriction p hp))
    (s : simplicialRightCone K ⟶ X) (hs : s ≫ p = 𝟙 _)
    (hcart : ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K, IsCartesianEdge p (e ≫ s)) :
    IsRelativeColimitDiagram p s := by
  let : SSet.InnerFibration p := hp.1
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : (simplicialRightCone K).Quasicategory := quasicategory_simplicialJoin K P
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration p
  let Z := coneNaturalFibration p hp
  have hZ : MarkedSSet.markedAnodyne.rlp Z.hom := MarkedSSet.rlp_markedAnodyne_naturalHom hp
  have hff := ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he)).1
  let : (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (𝟙 (simplicialRightCone K))) Z :
    SSet.{u}).Quasicategory := MarkedSSet.quasicategory_flatMapOver _ hZ
  let : (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram
      (simplicialRightConeDiagram.app K ≫ 𝟙 (simplicialRightCone K))) Z :
    SSet.{u}).Quasicategory := MarkedSSet.quasicategory_flatMapOver _ hZ
  have hmap :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).1 hff
  refine (@isPRelativeColimitDiagram_coneSection_iff K X _ _ p hp.1 s hs).2 fun x hx ↦ ?_
  obtain ⟨g, -, hθ⟩ := H p hp s hs hcart x hx
  exact hθ (hmap _ g)

/-- **HTT Lemma 6.3.3.6, for a quasicategory `K`, given the comparison step.** Let
`p : X ⟶ K ⋆ Δ⁰` be a Cartesian fibration classified by a colimit diagram
`p̄ : K ⋆ Δ⁰ ⟶ Cat∞ᵒᵖ`, and let `s` be a Cartesian section of `p`. Assuming
`CartesianSectionMappingComparisonAt` (implied by `CartesianSectionMappingComparison`, see
`cartesianSectionMappingComparisonAt_of_comparison`), `s` is a `p`-colimit diagram. Both
hypotheses are proved (`cartesianSectionMappingComparison`,
`cartesianSectionMappingComparisonAt`), and the unconditional statement for an arbitrary
simplicial set `K` is `isPRelativeColimitDiagram_of_isCartesianSection`.

HTT Proposition 3.3.3.1 (`isColimitDiagram_iff_cartesianSectionRestriction`) makes the
restriction `C̄ ⟶ C` of Cartesian sections a categorical equivalence, and
`isPRelativeColimitDiagram_of_isCartesianSection_of_comparison_of_restriction` concludes. -/
theorem isPRelativeColimitDiagram_of_isCartesianSection_of_comparison
    (H : CartesianSectionMappingComparisonAt.{u + 1}) {K X : SSet.{u + 1}} [K.Quasicategory]
    (pbar : simplicialRightCone K ⟶ catInfinity.{u}.op) (hpbar : IsColimitDiagram pbar)
    (p : X ⟶ simplicialRightCone K) (hp : IsCartesianFibration p)
    (hcl : CartesianFibrationClassifiedBy (coneNaturalFibration p hp) pbar)
    (s : simplicialRightCone K ⟶ X) (hs : s ≫ p = 𝟙 _)
    (hcart : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ simplicialRightCone K, IsCartesianEdge p (e ≫ s)) :
    IsRelativeColimitDiagram p s :=
  isPRelativeColimitDiagram_of_isCartesianSection_of_comparison_of_restriction H p hp
    ((isColimitDiagram_iff_cartesianSectionRestriction pbar _
      (MarkedSSet.rlp_markedAnodyne_naturalHom hp) hcl).1 hpbar) s hs hcart

end Printed

end

end HigherToposTheory
