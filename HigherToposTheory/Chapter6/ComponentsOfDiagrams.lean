module

public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter6.ConnectiveObjects
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.SpacesPointClasses
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.RightExact
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter7.InfinityToposConnectivity

/-!
# Finite products and maps to discrete objects

Let `X` be an `∞`-topos with final object `t`. Call an object `x` *weakly connected* here if every
`0`-truncated object `Z` satisfies `Hom(t, Z) ≅ Hom(x, Z)` in the homotopy category. We show that
every morphism from a finite product of such objects to a `0`-truncated object factors through `t`
(`IsInfinityTopos.exists_comp_eq_of_isProductDiagram`).

The proof uses a left exact localization `L : Fun(K, 𝒮) ⟶ X`. A diagram of spaces `P` has a map
`P ⟶ π₀P` to a diagram of sets. In `Fun(K, 𝒮)` a morphism which is bijective on the path components
of the values induces bijections on homotopy classes of maps to `0`-truncated objects, and by
adjunction so does its image under `L`. Path components commute with products of spaces, so this
applies to `∏ P_a ⟶ ∏ π₀P_a`. If all `L P_a` are weakly connected, then all `L (π₀P_a)` are final,
and so is `L (∏ π₀P_a)`, because `L` is left exact.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint
  exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Spaces -/

section Spaces

private theorem spacesπ₀_map_comp {y z w : spaces.{u}.HomotopyCategory} (f : y ⟶ z) (g : z ⟶ w)
    (c : spacesπ₀.obj y) : spacesπ₀.map (f ≫ g) c = spacesπ₀.map g (spacesπ₀.map f c) :=
  Functor.map_comp_apply spacesπ₀ f g c

/-- A `0`-truncated space is equivalent to the discrete space of its components. -/
private theorem exists_iso_discreteKan {W : spaces.{u} _⦋0⦌} (hW : IsTruncatedObject 0 W) :
    ∃ A : Type u, Nonempty (HomotopyCategory.mk W ≅
      HomotopyCategory.mk (spaces.ofKan (discreteKan A))) := by
  obtain ⟨W, rfl⟩ := spaces.vertexEquiv.symm.surjective W
  let : W.obj.KanComplex := W.property
  have h := isHomotopyTruncated_zero_iff_componentLabel.1 ((isTruncatedObject_spaces_iff 0 _).1 hW)
  let f : W ⟶ discreteKan (π₀ W.obj) := ObjectProperty.homMk (componentLabel W.obj)
  have := isIso_homMk_spacesEdgeOfHom f h
  exact ⟨_, ⟨@asIso _ _ _ _ _ this⟩⟩

/-- A map of spaces which is bijective on path components induces bijections on homotopy classes of
maps to `0`-truncated spaces. -/
private theorem bijective_comp_of_bijective_spacesπ₀_map {y z W : spaces.{u} _⦋0⦌}
    {m : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z} (hm : Function.Bijective (spacesπ₀.map m))
    (hW : IsTruncatedObject 0 W) :
    Function.Bijective fun φ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk W ↦ m ≫ φ := by
  obtain ⟨A, ⟨i⟩⟩ := exists_iso_discreteKan hW
  have h (y : spaces.{u} _⦋0⦌) := bijective_spacesπ₀_map (x := y) (A := A) rfl
  constructor
  · intro φ ψ hφ
    rw [← cancel_mono i.hom]
    refine (h z).1 (funext fun c ↦ ?_)
    obtain ⟨c, rfl⟩ := hm.2 c
    refine (spacesπ₀_map_comp _ _ _).symm.trans (Eq.trans ?_ (spacesπ₀_map_comp _ _ _))
    exact congrArg (fun f ↦ spacesπ₀.map f c) (by
      simpa only [Category.assoc] using congrArg (· ≫ i.hom) hφ)
  · intro φ
    obtain ⟨ψ, hψ⟩ := (h z).2 fun c ↦
      spacesπ₀.map (φ ≫ i.hom) ((Equiv.ofBijective _ hm).symm c)
    refine ⟨ψ ≫ i.inv, ?_⟩
    dsimp only
    rw [← Category.assoc, Iso.comp_inv_eq]
    refine (h y).1 (funext fun c ↦ ?_)
    refine (spacesπ₀_map_comp _ _ _).trans ((congrFun hψ _).trans ?_)
    exact congrArg (spacesπ₀.map (φ ≫ i.hom)) ((Equiv.ofBijective _ hm).symm_apply_apply c)

/-- Path components commute with products of spaces. -/
private theorem bijective_spacesπ₀_legs {A : Type (u + 1)}
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Discrete A)) ⟶ spaces.{u}}
    (hq : IsProductDiagram q) :
    Function.Bijective fun (c : spacesπ₀.obj (HomotopyCategory.mk (limitConeApex q))) (a : A) ↦
      spacesπ₀.map (homMk (limitConeLeg q (discreteVertex a))) c := by
  let pt := spaces.ofKan onePointSpace.{u}
  let e₀ : spacesπ₀.obj (HomotopyCategory.mk pt) := π₀.mk (X := onePointSpace.obj) PUnit.unit
  have key (y : spaces.{u} _⦋0⦌) : Function.Bijective
      fun f : HomotopyCategory.mk pt ⟶ HomotopyCategory.mk y ↦ spacesπ₀.map f e₀ := by
    constructor
    · intro f g h
      obtain ⟨f, rfl⟩ := exists_edge_of_homotopyCategory_hom f
      obtain ⟨g, rfl⟩ := exists_edge_of_homotopyCategory_hom g
      exact homMk_eq_of_π₀_mk_eq f g ((spacesπ₀_map_homMk f _).symm.trans
        (h.trans (spacesπ₀_map_homMk g _)))
    · intro c
      obtain ⟨c, rfl⟩ := π₀.mk_surjective c
      obtain ⟨e, he⟩ := exists_edge_onePointSpace _ c
      exact ⟨homMk e, (spacesπ₀_map_homMk e _).trans (congrArg π₀.mk he)⟩
  constructor
  · intro c d h
    obtain ⟨f, rfl⟩ := (key _).2 c
    obtain ⟨g, rfl⟩ := (key _).2 d
    refine congrArg (fun f ↦ spacesπ₀.map f e₀) (hq.hom_ext fun a ↦ (key _).1 ?_)
    exact (spacesπ₀_map_comp _ _ _).trans ((congrFun h a).trans (spacesπ₀_map_comp _ _ _).symm)
  · intro c
    choose f hf using fun a ↦ (key _).2 (c a)
    obtain ⟨χ, hχ⟩ := hq.exists_comp_leg f
    refine ⟨spacesπ₀.map χ e₀, funext fun a ↦ ?_⟩
    exact (spacesπ₀_map_comp _ _ _).symm.trans
      ((congrArg (fun f ↦ spacesπ₀.map f e₀) (hχ a)).trans (hf a))

end Spaces

/-! ### Diagrams of spaces -/

section Diagrams

variable {K : SSet.{u + 1}}

/-- A morphism of diagrams of spaces which is bijective on the path components of all values induces
bijections on homotopy classes of maps to `0`-truncated diagrams. -/
private theorem bijective_comp_of_bijective_componentsAt
    {F G W : ((ihom K).obj spaces.{u}) _⦋0⦌} {m : HomotopyCategory.mk F ⟶ HomotopyCategory.mk G}
    (hm : ∀ x, Function.Bijective ((componentsAt x).map m)) (hW : IsTruncatedObject 0 W) :
    Function.Bijective fun φ : HomotopyCategory.mk G ⟶ HomotopyCategory.mk W ↦ m ≫ φ := by
  let : ((ihom K).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨m, rfl⟩ := exists_edge_of_homotopyCategory_hom m
  obtain ⟨a, rfl⟩ := (functionSpaceVertexEquiv K spaces.{u}).surjective F
  obtain ⟨b, rfl⟩ := (functionSpaceVertexEquiv K spaces.{u}).surjective G
  obtain ⟨c, rfl⟩ := (functionSpaceVertexEquiv K spaces.{u}).surjective W
  change Edge (functionSpaceVertexEquiv K spaces.{u} a) (functionSpaceVertexEquiv K _ b) at m
  have hc (x) : IsTruncatedObject 0 (c.app (op ⦋0⦌) x) :=
    eval_functionSpaceVertex c x ▸ (presheaves.isLeftExact_value K x).isTruncatedObject_map
      (fun _ hJ p ↦ presheaves.finiteLimits_functorSpace K hJ p) 0 hW
  have hmx (x) : Function.Bijective (spacesπ₀.map (homMk (functionSpaceEdgeValue m x))) := by
    have h : spacesπ₀.map (homMk (functionSpaceEdgeValue m x)) =
        ↾(componentsAtEquiv b x ∘ (componentsAt x).map (homMk m) ∘
          (componentsAtEquiv a x).symm) := by
      ext c
      obtain ⟨c, rfl⟩ := (componentsAtEquiv a x).surjective c
      refine (componentsAtEquiv_map m x c).symm.trans ?_
      simp
    rw [h]
    exact (componentsAtEquiv b x).bijective.comp
      ((hm x).comp (componentsAtEquiv a x).symm.bijective)
  have hx (x) := bijective_comp_of_bijective_spacesπ₀_map (hmx x) (hc x)
  -- The value at a vertex is compatible with composition.
  have hcomp {f : Edge (functionSpaceVertexEquiv K spaces.{u} b) (functionSpaceVertexEquiv K _ c)}
      {g : Edge (functionSpaceVertexEquiv K spaces.{u} a) (functionSpaceVertexEquiv K _ c)}
      (h : homMk m ≫ homMk f = homMk g) (x) : homMk (functionSpaceEdgeValue m x) ≫
        homMk (functionSpaceEdgeValue f x) = homMk (functionSpaceEdgeValue g x) := by
    have key {y z w y' z' w' : spaces.{u} _⦋0⦌} {e : Edge y z} {f : Edge z w} {g : Edge y w}
        (hy : y = y') (hz : z = z') (hw : w = w') (h : homMk e ≫ homMk f = homMk g) :
        homMk (e.ofEq hy hz) ≫ homMk (f.ofEq hz hw) = homMk (g.ofEq hy hw) := by
      subst hy hz hw
      exact h
    exact key _ _ _ (((mapHomotopyCategory (evalAtVertex x _)).map_comp _ _).symm.trans
      (congrArg (mapHomotopyCategory (evalAtVertex x _)).map h))
  constructor
  · intro φ ψ h
    obtain ⟨φ, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
    obtain ⟨ψ, rfl⟩ := exists_edge_of_homotopyCategory_hom ψ
    obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom (homMk m ≫ homMk φ)
    exact homMk_eq_of_functionSpaceEdgeValue hc fun x ↦ (hx x).1
      ((hcomp hg.symm x).trans (hcomp (h.symm.trans hg.symm) x).symm)
  · intro φ
    obtain ⟨g, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
    choose t ht using fun x ↦ (hx x).2 (homMk (functionSpaceEdgeValue g x))
    dsimp only at ht
    have hn ⦃x y : K _⦋0⦌⦄ (e : Edge x y) : homMk (e.map b) ≫ t y = t x ≫ homMk (e.map c) := by
      refine (bijective_comp_of_bijective_spacesπ₀_map (hmx x) (hc y)).1 ?_
      dsimp only
      rw [← Category.assoc, ← Category.assoc, ← homMk_functionSpaceEdgeValue_naturality, ht,
        Category.assoc, ht]
      exact homMk_functionSpaceEdgeValue_naturality g e
    obtain ⟨f, hf⟩ := exists_edge_functionSpace_of_natural b c hc t hn
    obtain ⟨g', hg'⟩ := exists_edge_of_homotopyCategory_hom (homMk m ≫ homMk f)
    refine ⟨homMk f, hg'.symm.trans (homMk_eq_of_functionSpaceEdgeValue hc fun x ↦ ?_)⟩
    rw [← hcomp hg'.symm x, hf, ht]

/-- Every diagram of spaces has a morphism to a `0`-truncated diagram which is bijective on the path
components of all values. -/
private theorem exists_bijective_componentsAt (P : ((ihom K).obj spaces.{u}) _⦋0⦌) :
    ∃ (T : ((ihom K).obj spaces.{u}) _⦋0⦌)
      (χ : HomotopyCategory.mk P ⟶ HomotopyCategory.mk T), IsTruncatedObject 0 T ∧
        ∀ x, Function.Bijective ((componentsAt x).map χ) := by
  obtain ⟨a, rfl⟩ := (functionSpaceVertexEquiv K spaces.{u}).surjective P
  let Ψ := mapHomotopyCategory a ⋙ spacesπ₀
  obtain ⟨e, he⟩ := exists_edge_setDiagram Ψ a (𝟙 _)
  refine ⟨_, homMk e, isTruncatedObject_functionSpaceVertexEquiv _
    (isTruncatedObject_setDiagram_vertex Ψ), fun x ↦ ?_⟩
  have h : (componentsAtEquiv (setDiagram Ψ) x).trans (discretePointEquiv (setDiagram_vertex Ψ x)) ∘
      (componentsAt x).map (homMk e) = componentsAtEquiv a x := by
    funext c
    exact (congrArg _ (componentsAtEquiv_map e x c)).trans (he x _)
  exact (Function.Bijective.of_comp_iff' (Equiv.bijective _) _).1
    (h ▸ (componentsAtEquiv a x).bijective)

/-- Path components of values commute with finite products of diagrams of spaces. -/
private theorem bijective_componentsAt_legs {A : Type (u + 1)} [Finite A]
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Discrete A)) ⟶ (ihom K).obj spaces.{u}}
    (hq : IsProductDiagram q) (x : K _⦋0⦌) : Function.Bijective
      fun (c : (componentsAt x).obj (HomotopyCategory.mk (limitConeApex q))) (a : A) ↦
        (componentsAt x).map (homMk (limitConeLeg q (discreteVertex a))) c := by
  have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  have h := bijective_spacesπ₀_legs (q := q ≫ evalAtVertex x spaces.{u})
    ((presheaves.isLeftExact_value K x).isLimitDiagram_postcomp this hq)
  simp only [homMk_limitConeLeg_comp] at h
  exact h

end Diagrams

/-! ### Left exact localizations -/

section Localization

variable {K X : SSet.{u + 1}} [X.Quasicategory]
  {L : (ihom K).obj spaces.{u} ⟶ X} {R : X ⟶ (ihom K).obj spaces.{u}}

/-- The image under `L` of a morphism of diagrams of spaces which is bijective on path components
induces bijections on homotopy classes of maps to `0`-truncated objects. -/
private theorem bijective_map_comp_of_bijective_componentsAt
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR' : IsLeftExact R)
    (hX : ∀ ⦃J : SSet.{u + 1}⦄, J.Finite → ∀ p : J ⟶ X, ∃ c, IsInfinityLimit p c)
    {F G : ((ihom K).obj spaces.{u}) _⦋0⦌} {m : HomotopyCategory.mk F ⟶ HomotopyCategory.mk G}
    (hm : ∀ x, Function.Bijective ((componentsAt x).map m)) {Z : X _⦋0⦌}
    (hZ : IsTruncatedObject 0 Z) : Function.Bijective
      fun φ : (mapHomotopyCategory L).obj (HomotopyCategory.mk G) ⟶ HomotopyCategory.mk Z ↦
        (mapHomotopyCategory L).map m ≫ φ := by
  let : ((ihom K).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj
  let adj := ordinaryAdjunction η hη
  have h := bijective_comp_of_bijective_componentsAt hm (hR'.isTruncatedObject_map hX 0 hZ)
  have heq : (fun φ : (mapHomotopyCategory L).obj (HomotopyCategory.mk G) ⟶
      HomotopyCategory.mk Z ↦ (mapHomotopyCategory L).map m ≫ φ) =
      (adj.homEquiv _ _).symm ∘ (fun φ ↦ m ≫ φ) ∘ adj.homEquiv _ _ := by
    funext φ
    exact ((Equiv.symm_apply_eq _).2 (adj.homEquiv_naturality_left m φ).symm).symm
  rw [heq]
  exact (adj.homEquiv _ _).symm.bijective.comp (h.comp (adj.homEquiv _ _).bijective)

/-- An `∞`-topos is a left exact localization of a quasicategory of diagrams of spaces. -/
private theorem exists_functorSpaces_localization (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ (K : SSet.{u + 1}) (L : (ihom K).obj spaces.{u} ⟶ X) (R : X ⟶ (ihom K).obj spaces.{u}),
      IsQuasicategoryLeftAdjoint L R ∧ SimplicialMap.IsFullyFaithful R ∧ IsLeftExact L := by
  obtain ⟨C, hC, L, R, hAdj, hR, hL, -⟩ := hX
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    uliftFunctorSelfIso.{u + 1} _
  let K : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let D := (ihom K).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
  change PresheafAmbient.presheaves.{u, u + 1} C ≅ D at e
  have he : IsLeftExact e.inv := by
    let : D.op.Quasicategory := quasicategory_op
    let : (PresheafAmbient.presheaves.{u, u + 1} C).op.Quasicategory := quasicategory_op
    exact (isKappaLeftExact_iff_op _ _).2
      (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map e.inv))
  refine ⟨K, e.inv ≫ L, R ≫ e.hom,
    hAdj.of_endpointIso e.symm (Iso.refl X) (by simp) (by simp), ?_, he.comp hL⟩
  exact hR.comp ((SimplicialFunctor.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)).1

omit [X.Quasicategory] in
private theorem finiteLimits (hX : IsInfinityTopos.{u, u + 1} X) ⦃J : SSet.{u + 1}⦄
    (_ : J.Finite) (p : J ⟶ X) : ∃ c, IsInfinityLimit p c := by
  obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isLimitDiagram J p
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
    (isInfinityLimit_iff_isLimitDiagram p _).2 ?_⟩
  rwa [Equiv.apply_symm_apply]

private theorem isLeftExact_right (hX : IsInfinityTopos.{u, u + 1} X)
    (hAdj : IsQuasicategoryLeftAdjoint L R) : IsLeftExact R := by
  let : ((ihom K).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun J hJ p ↦ finiteLimits hX hJ p)]
  exact fun J _ p hp ↦ hAdj.isLimitDiagram_comp p hp

/-- **Finite products of weakly connected objects.** Let `t` be a final object of an `∞`-topos and
let `q` be a product diagram of a finite family of objects `x a`. Suppose that for every
`0`-truncated object `Z`, composition with `x a ⟶ t` is a bijection from the homotopy classes of
morphisms `t ⟶ Z` to those of morphisms `x a ⟶ Z`. Then every morphism from the cone point of `q`
to a `0`-truncated object factors through `t` in the homotopy category. -/
theorem IsInfinityTopos.exists_comp_eq_of_isProductDiagram (hX : IsInfinityTopos.{u, u + 1} X)
    {t : X _⦋0⦌} (ht : IsFinal X t) {A : Type (u + 1)} [Finite A]
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Discrete A)) ⟶ X} (hq : IsProductDiagram q)
    (h : ∀ (a : A) (f : HomotopyCategory.mk ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌)
      (discreteVertex a)) ⟶ HomotopyCategory.mk t) (Z : X _⦋0⦌), IsTruncatedObject 0 Z →
        Function.Bijective fun c : HomotopyCategory.mk t ⟶ HomotopyCategory.mk Z ↦ f ≫ c)
    {Z : X _⦋0⦌} (hZ : IsTruncatedObject 0 Z)
    (f : HomotopyCategory.mk (limitConeApex q) ⟶ HomotopyCategory.mk t)
    (φ : HomotopyCategory.mk (limitConeApex q) ⟶ HomotopyCategory.mk Z) :
    ∃ c : HomotopyCategory.mk t ⟶ HomotopyCategory.mk Z, f ≫ c = φ := by
  have hXlim := finiteLimits hX
  obtain ⟨K, L, R, hAdj, hR, hL⟩ := exists_functorSpaces_localization hX
  let D := (ihom K).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hDlim : ∀ ⦃J : SSet.{u + 1}⦄, J.Finite → ∀ p : J ⟶ D, ∃ c, IsInfinityLimit p c :=
    fun _ hJ p ↦ presheaves.finiteLimits_functorSpace K hJ p
  have hR' := isLeftExact_right hX hAdj
  have hJ : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  have hDprod (x : A → D _⦋0⦌) :
      ∃ q : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Discrete A)) ⟶ D,
      simplicialJoinInr _ _ ≫ q = discreteDiagram x ∧ IsProductDiagram q := by
    obtain ⟨c, hc⟩ := hDlim hJ (discreteDiagram x)
    exact ⟨_, (simplicialOvercategoryVertexEquiv _ c).property,
      (isInfinityLimit_iff_isLimitDiagram _ c).1 hc⟩
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal t).1
    ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)).isTerminal_homotopyCategory
  -- The product `P` of the diagrams of spaces which represent the given objects.
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj
  obtain ⟨ff⟩ := hR.ordinary
  let := ff.full
  let := ff.faithful
  let adj := ordinaryAdjunction η hη
  obtain ⟨qP, hqP, hP⟩ := hDprod fun a ↦ R.app _ ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌)
    (discreteVertex a))
  let P (a : A) : D _⦋0⦌ := (simplicialJoinInr _ _ ≫ qP).app (op ⦋0⦌) (discreteVertex a)
  have hi (a : A) : Nonempty ((mapHomotopyCategory L).obj (HomotopyCategory.mk (P a)) ≅
      HomotopyCategory.mk ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a))) := by
    dsimp only [P]
    rw [hqP, discreteDiagram_app_zero]
    exact ⟨@asIso _ _ _ _ (adj.counit.app (HomotopyCategory.mk _))
      (show IsIso (adj.counit.app (HomotopyCategory.mk _)) from inferInstance)⟩
  let i := fun a ↦ (hi a).some
  -- The product `Q` of their diagrams of path components.
  choose T χ hT hχ using fun a ↦ exists_bijective_componentsAt (P a)
  obtain ⟨qQ, hqQ, hQ⟩ := hDprod T
  let Q (a : A) : D _⦋0⦌ := (simplicialJoinInr _ _ ≫ qQ).app (op ⦋0⦌) (discreteVertex a)
  have hχ' (a : A) : ∃ χ : HomotopyCategory.mk (P a) ⟶ HomotopyCategory.mk (Q a),
      IsTruncatedObject 0 (Q a) ∧ ∀ x, Function.Bijective ((componentsAt x).map χ) := by
    have key (y : D _⦋0⦌) (hy : y = T a) : ∃ χ : HomotopyCategory.mk (P a) ⟶
        HomotopyCategory.mk y, IsTruncatedObject 0 y ∧
          ∀ x, Function.Bijective ((componentsAt x).map χ) := by
      subst hy
      exact ⟨χ a, hT a, hχ a⟩
    exact key _ (by dsimp only [Q]; rw [hqQ, discreteDiagram_app_zero])
  choose χ' hQ₀ hχ' using hχ'
  -- The objects `L (Q a)` are final, and so is `L` of their product.
  have hfin (a : A) : IsTruncatedObject (-2) (L.app _ (Q a)) := by
    let k := (mapHomotopyCategory L).map (χ' a)
    let f := (i a).hom ≫ hterm.from _
    have hk := bijective_map_comp_of_bijective_componentsAt hAdj hR' hXlim (hχ' a)
      (hL.isTruncatedObject_map hDlim 0 (hQ₀ a))
    obtain ⟨c, hc⟩ := (h a (hterm.from _) _ (hL.isTruncatedObject_map hDlim 0 (hQ₀ a))).2
      ((i a).inv ≫ k)
    dsimp only at hc
    have hkc : k ≫ hterm.from _ ≫ c = k := by
      rw [← Category.assoc, hterm.hom_ext (k ≫ hterm.from _) ((i a).hom ≫ hterm.from _),
        Category.assoc, hc]
      exact (i a).hom_inv_id_assoc k
    let e : HomotopyCategory.mk (L.app _ (Q a)) ≅ HomotopyCategory.mk t :=
      ⟨hterm.from _, c, hk.1 (hkc.trans (Category.comp_id _).symm), hterm.hom_ext _ _⟩
    exact (isTruncatedObject_iff_of_iso e (-2)).2 ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)
  have hLQ : IsProductDiagram (qQ ≫ L) := hL.isLimitDiagram_postcomp hJ hQ
  have hLP : IsProductDiagram (qP ≫ L) := hL.isLimitDiagram_postcomp hJ hP
  have hLQ₀ : IsTruncatedObject (-2) (limitConeApex (qQ ≫ L)) :=
    hLQ.isTruncatedObject fun v ↦ by
      obtain ⟨a, rfl⟩ : ∃ a, discreteVertex a = v :=
        ⟨(nerveEquiv v).as, ComposableArrows.ext₀ rfl⟩
      exact hfin a
  obtain ⟨hterm'⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1 hLQ₀).isTerminal_homotopyCategory
  -- The map `P ⟶ Q` is bijective on path components.
  obtain ⟨ζ, hζ⟩ := hQ.exists_comp_leg fun a ↦ homMk (limitConeLeg qP (discreteVertex a)) ≫ χ' a
  have hζ' (x : K _⦋0⦌) : Function.Bijective ((componentsAt x).map ζ) := by
    refine (Function.Bijective.of_comp_iff' (bijective_componentsAt_legs hQ x) _).1 ?_
    refine Eq.mpr (congrArg Function.Bijective ?_)
      ((Function.Bijective.piMap fun a ↦ hχ' a x).comp (bijective_componentsAt_legs hP x))
    funext c a
    refine (Functor.map_comp_apply (componentsAt x) _ _ c).symm.trans (Eq.trans ?_
      (Functor.map_comp_apply (componentsAt x) _ _ c))
    exact congrArg (fun f ↦ (componentsAt x).map f c) (hζ a)
  -- The cone point of `q` is a retract of `L P`.
  obtain ⟨j, hj⟩ := hLP.exists_comp_leg fun a ↦
    homMk (limitConeLeg q (discreteVertex a)) ≫ (i a).inv
  obtain ⟨r, hr⟩ := hq.exists_comp_leg fun a ↦
    homMk (limitConeLeg (qP ≫ L) (discreteVertex a)) ≫ (i a).hom
  have hjr : j ≫ r = 𝟙 _ := hq.hom_ext fun a ↦
    (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (hr a)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (i a).hom) (hj a)).trans
        ((Category.assoc _ _ _).trans ((congrArg (homMk (limitConeLeg q (discreteVertex a)) ≫ ·)
          (i a).inv_hom_id).trans ((Category.comp_id _).trans (Category.id_comp _).symm))))))
  obtain ⟨φ', hφ'⟩ :=
    (bijective_map_comp_of_bijective_componentsAt hAdj hR' hXlim hζ' hZ).2 (r ≫ φ)
  dsimp only at hφ'
  refine ⟨hterm'.from _ ≫ φ', ?_⟩
  have h₁ : f ≫ hterm'.from _ = j ≫ (mapHomotopyCategory L).map ζ := hterm'.hom_ext _ _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ') h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hφ').trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ) hjr).trans (Category.id_comp _))))))

/-- **Existence of `0`-truncations.** Every object `x` of an `∞`-topos has a morphism to a
`0`-truncated object which exhibits it as a `0`-truncation of `x`. This is the case `k = 0` of
[HTT Proposition 5.5.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=515) for
`∞`-topoi, on objects. -/
theorem IsInfinityTopos.exists_isLocalizationMorphism_truncatedObjectProperty_zero
    (hX : IsInfinityTopos.{u, u + 1} X) (x : X _⦋0⦌) : ∃ (y : X _⦋0⦌) (u : Edge x y),
      IsLocalizationMorphism (truncatedObjectProperty 0 X) (SSet.yonedaEquiv.symm u.edge) := by
  obtain ⟨K, L, R, hAdj, hR, hL⟩ := exists_functorSpaces_localization hX
  let D := (ihom K).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj
  obtain ⟨ff⟩ := hR.ordinary
  let := ff.full
  let := ff.faithful
  let adj := ordinaryAdjunction η hη
  have := show IsIso (adj.counit.app (HomotopyCategory.mk x)) from inferInstance
  let i := @asIso _ _ _ _ (adj.counit.app (HomotopyCategory.mk x)) this
  obtain ⟨T, χ, hT, hχ⟩ := exists_bijective_componentsAt (R.app _ x)
  obtain ⟨u, hu⟩ := exists_edge_of_homotopyCategory_hom (i.inv ≫ (mapHomotopyCategory L).map χ)
  change Edge x (L.app _ T) at u
  refine ⟨L.app _ T, u, isLocalizationMorphism_zero_of_bijective u (hL.isTruncatedObject_map
    (fun _ hJ p ↦ presheaves.finiteLimits_functorSpace K hJ p) 0 hT) fun Z hZ ↦ ?_⟩
  have h := bijective_map_comp_of_bijective_componentsAt hAdj (isLeftExact_right hX hAdj)
    (finiteLimits hX) hχ hZ
  have heq : (fun s : HomotopyCategory.mk (L.app _ T) ⟶ HomotopyCategory.mk Z ↦ homMk u ≫ s) =
      (fun s ↦ i.inv ≫ s) ∘ fun s ↦ (mapHomotopyCategory L).map χ ≫ s := by
    funext s
    exact (congrArg (· ≫ s) hu).trans (Category.assoc _ _ _)
  rw [heq]
  exact Function.Bijective.comp
    ⟨fun _ _ h ↦ (cancel_epi i.inv).1 h, fun c ↦ ⟨i.hom ≫ c, i.inv_hom_id_assoc c⟩⟩ h

end Localization

end

end HigherToposTheory
