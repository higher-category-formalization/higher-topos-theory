module

public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter6.InitialSheaves
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter6.SlicePullbacks
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter7.EffectiveEpimorphismZeroTruncation
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import HigherToposTheory.Chapter7.YonedaPathComponents
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter5.DiagramsIntoTruncated
import all HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter7.SkyscraperSheaves

/-!
# Subobjects of representable presheaves given by sieves

Let `C` be a small ∞-category and let `P(C)` be the ∞-category of presheaves of spaces on `C`. A
sieve `S` on an object `c` corresponds to a monomorphism `m : U ⟶ j(c)` of presheaves such that
`j(e)` factors through `m` exactly for the edges `e` in `S`. This is a part of
[HTT Proposition 6.2.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597) (April 2017,
printed p. 579). It is used for HTT Remark 7.2.1.16 in `Chapter7/HomotopyCategorySheaves.lean`.

## Main results

All statements are in the homotopy category of `P(C)`, and sieves are sieves in the ordinary
category `hC`, see `sieveEquivObjectSieve`.

- `correspondsToSieve_iff`: the relation `SiteSheaves.CorrespondsToSieve` in these terms.
- `isEffectiveEpimorphism_of_yoneda_lift`: a morphism `F ⟶ G` of presheaves is an effective
  epimorphism if all morphisms from representable presheaves to `G` lift to `F`.
- `exists_factorization_of_yoneda`: a morphism `F ⟶ G` factors through a monomorphism `M ⟶ G` if its
  restrictions to all representable presheaves over `F` do.
- `exists_isMonomorphism_forall_iff`: every sieve on `c` corresponds to a monomorphism `U ⟶ j(c)`.
- `exists_iso_of_forall_iff`: this monomorphism is unique up to equivalence over `j(c)`.

## Existence

Let `Φ` be the functor of sets which sends `x` to the set of components of the value of `j(c)` at
`x`. The sieve gives a subfunctor of `Φ`, the union of the images of the morphisms `j(e)` for `e` in
the sieve. Collapse this subfunctor to a point, and regard the result as a discrete presheaf `T`.
Then `U` is the pullback of the base point of `T` along `j(c) ⟶ T`. The tools for diagrams of sets
are those of `Chapter7/InfinityToposConnectivity.lean`, where they are private.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint
  exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.SieveSubobjects

noncomputable section

/-! ### Discrete diagrams of spaces -/

/-- The diagram of discrete spaces given by a functor to sets. -/
private def setDiagram {K : SSet.{u + 1}} (Ψ : K.HomotopyCategory ⥤ Type u) :
    K ⟶ spaces.{u} :=
  nerveAdjunction.unit.app K ≫ discreteSpacesDiagram Ψ

private theorem setDiagram_edge {K : SSet.{u + 1}} (Ψ : K.HomotopyCategory ⥤ Type u)
    {x y : K _⦋0⦌} (e : Edge x y) :
    (e.map (setDiagram Ψ)).edge =
      (spacesEdgeOfHom (discreteKanFunctor.map (Ψ.map (homMk e)))).edge := by
  change discreteSpaces.app _ (((nerveAdjunction.unit.app K).app _ e.edge) ⋙ Ψ) = _
  rw [unit_edge]
  change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)
    (((ComposableArrows.mk₁ (homMk e) : ComposableArrows _ 1) ⋙ Ψ) ⋙ discreteKanFunctor) =
      (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _
  exact congrArg _ (ComposableArrows.ext₁ rfl rfl (by simp))

private theorem setDiagram_vertex {K : SSet.{u + 1}} (Ψ : K.HomotopyCategory ⥤ Type u)
    (x : K _⦋0⦌) : (setDiagram Ψ).app (op ⦋0⦌) x =
      spaces.ofKan (discreteKan (Ψ.obj (HomotopyCategory.mk x))) :=
  ((Edge.id x).map (setDiagram Ψ)).src_eq.symm.trans
    ((congrArg _ (setDiagram_edge Ψ (Edge.id x))).trans (Edge.src_eq _))

private theorem isTruncatedObject_setDiagram_vertex {K : SSet.{u + 1}}
    (Ψ : K.HomotopyCategory ⥤ Type u) (x : K _⦋0⦌) :
    IsTruncatedObject 0 ((setDiagram Ψ).app (op ⦋0⦌) x) := by
  rw [setDiagram_vertex]
  exact (isTruncatedObject_spaces_iff 0 _).2 (isHomotopyTruncated_zero_const _)

/-- **Maps from a diagram of spaces to a diagram of sets.** They are given by natural maps on path
components. -/
private theorem exists_edge_setDiagram {K : SSet.{u + 1}} (Ψ : K.HomotopyCategory ⥤ Type u)
    (a : K ⟶ spaces.{u}) (φ : mapHomotopyCategory a ⋙ spacesπ₀ ⟶ Ψ) :
    ∃ e : Edge (functionSpaceVertexEquiv K spaces.{u} a)
        (functionSpaceVertexEquiv K spaces.{u} (setDiagram Ψ)),
      ∀ x c, discretePointEquiv (setDiagram_vertex Ψ x)
        (spacesπ₀.map (homMk (functionSpaceEdgeValue e x)) c) =
          φ.app (HomotopyCategory.mk x) c := by
  choose t ht using fun x ↦ (bijective_spacesπ₀_map (x := a.app (op ⦋0⦌) x)
    (setDiagram_vertex Ψ x)).2 fun c ↦
      (discretePointEquiv (setDiagram_vertex Ψ x)).symm (φ.app (HomotopyCategory.mk x) c)
  have ht' (x) (c) : discretePointEquiv (setDiagram_vertex Ψ x) (spacesπ₀.map (t x) c) =
      φ.app (HomotopyCategory.mk x) c :=
    ((Equiv.symm_apply_eq _).1 (congrFun (ht x) c).symm).symm
  suffices h : _ by
    obtain ⟨e, he⟩ := exists_edge_functionSpace_of_natural a (setDiagram Ψ)
      (isTruncatedObject_setDiagram_vertex Ψ) t h
    exact ⟨e, fun x c ↦ by rw [he, ht']⟩
  refine fun x y e ↦ (bijective_spacesπ₀_map (setDiagram_vertex Ψ y)).1 (funext fun c ↦ ?_)
  · apply (discretePointEquiv (setDiagram_vertex Ψ y)).injective
    simp only [Functor.map_comp]
    refine (ht' y _).trans (Eq.trans ?_ (discretePointEquiv_map (setDiagram_vertex Ψ x)
      (setDiagram_vertex Ψ y) (Ψ.map (homMk e)) (e.map (setDiagram Ψ)) (setDiagram_edge Ψ e)
        (spacesπ₀.map (t x) c)).symm)
    refine Eq.trans ?_ (congrArg (Ψ.map (homMk e)) (ht' x c).symm)
    exact ConcreteCategory.congr_hom (φ.naturality (homMk e)) c


/-! ### Path components of the values of a diagram -/

section Values

variable {K : SSet.{u + 1}}

/-- The values of a morphism of diagrams are natural. -/
private theorem homMk_functionSpaceEdgeValue_naturality {C : SSet.{u}} {K : SSet.{u}}
    {a b : K ⟶ C} (g : Edge (functionSpaceVertexEquiv K C a) (functionSpaceVertexEquiv K C b))
    {x y : K _⦋0⦌} (e : Edge x y) :
    homMk (e.map a) ≫ homMk (functionSpaceEdgeValue g y) =
      homMk (functionSpaceEdgeValue g x) ≫ homMk (e.map b) := by
  let G := uncurry (SSet.yonedaEquiv.symm g.edge)
  let s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := (SSet.yonedaEquiv.symm e.edge ▷ Δ[1]) ≫ G
  have h₁ (i : Fin 2) (z : K _⦋0⦌) (hz : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm i) = z) :
      SSet.yonedaEquiv.symm (functionSpaceEdgeValue g z).edge =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ s := by
    rw [functionSpaceEdgeValue_edge, ← SSet.yonedaEquiv_symm_comp, comp_evalAtVertex,
      ← Category.assoc, lift_whiskerRight, SSet.const_comp, hz]
  have h₀ (i : Fin 2) (d : K ⟶ C) (hd : ((functionSpaceVertexEquiv K C d)) =
      ((ihom K).obj C).δ i.rev g.edge) :
      SSet.yonedaEquiv.symm (e.map d).edge =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ s := by
    have hc : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
        stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ i.rev := by
      match i with
      | 0 => exact (congrArg _ stdSimplex.δ_one_eq_const).trans (SSet.comp_const _ _) |>.symm
      | 1 => exact (congrArg _ stdSimplex.δ_zero_eq_const).trans (SSet.comp_const _ _) |>.symm
    rw [← Category.assoc, lift_whiskerRight, Category.id_comp, hc, ← lift_whiskerLeft,
      Category.assoc, ← uncurry_natural_left, stdSimplex.δ_comp_yonedaEquiv_symm, ← hd,
      uncurry_functionSpaceVertex, lift_fst_assoc, SSet.yonedaEquiv_symm_comp]
    rfl
  exact homMk_comp_eq_of_square (h₀ 0 a g.src_eq.symm) (h₁ 0 x (SlicePullback.edge_app_zero e))
    (h₁ 1 y (SlicePullback.edge_app_one e)) (h₀ 1 b g.tgt_eq.symm)

/-- The path components of the value of a diagram of spaces at a vertex. -/
private def componentsAt (x : K _⦋0⦌) :
    HomotopyCategory ((ihom K).obj spaces.{u}) ⥤ Type u :=
  mapHomotopyCategory (evalAtVertex x spaces.{u}) ⋙ spacesπ₀

private def componentsAtEquiv (a : K ⟶ spaces.{u}) (x : K _⦋0⦌) :
    (componentsAt x).obj (HomotopyCategory.mk (functionSpaceVertexEquiv K spaces.{u} a)) ≃
      spacesπ₀.obj (HomotopyCategory.mk (a.app (op ⦋0⦌) x)) :=
  Equiv.cast (congrArg (fun a ↦ spacesπ₀.obj (HomotopyCategory.mk a))
    (eval_functionSpaceVertex a x))

private theorem componentsAtEquiv_map {a b : K ⟶ spaces.{u}}
    (g : Edge (functionSpaceVertexEquiv K spaces.{u} a) (functionSpaceVertexEquiv K spaces.{u} b))
    (x : K _⦋0⦌) (c) : componentsAtEquiv b x ((componentsAt x).map (homMk g) c) =
      spacesπ₀.map (homMk (functionSpaceEdgeValue g x)) (componentsAtEquiv a x c) := by
  have key {y z y' z' : spaces.{u} _⦋0⦌} (e : Edge y z) (hy : y = y') (hz : z = z')
      (c : spacesπ₀.obj (HomotopyCategory.mk y)) :
      Equiv.cast (congrArg (fun a ↦ spacesπ₀.obj (HomotopyCategory.mk a)) hz)
        (spacesπ₀.map (homMk e) c) = spacesπ₀.map (homMk (e.ofEq hy hz))
          (Equiv.cast (congrArg (fun a ↦ spacesπ₀.obj (HomotopyCategory.mk a)) hy) c) := by
    subst hy hz
    rfl
  exact key (g.map (evalAtVertex x spaces.{u})) _ _ c

/-- Morphisms into a diagram of sets are determined by their values on path components. -/
private theorem hom_setDiagram_ext {F : ((ihom K).obj spaces.{u}) _⦋0⦌}
    {Ψ : K.HomotopyCategory ⥤ Type u}
    {φ ψ : HomotopyCategory.mk F ⟶
      HomotopyCategory.mk (functionSpaceVertexEquiv K spaces.{u} (setDiagram Ψ))}
    (h : ∀ x c, (componentsAt x).map φ c = (componentsAt x).map ψ c) : φ = ψ := by
  let : ((ihom K).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨a, rfl⟩ := (functionSpaceVertexEquiv K spaces.{u}).surjective F
  obtain ⟨f, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  obtain ⟨g, rfl⟩ := exists_edge_of_homotopyCategory_hom ψ
  refine homMk_eq_of_functionSpaceEdgeValue (isTruncatedObject_setDiagram_vertex Ψ) fun x ↦
    (bijective_spacesπ₀_map (setDiagram_vertex Ψ x)).1 (funext fun c ↦ ?_)
  obtain ⟨c, rfl⟩ := (componentsAtEquiv a x).surjective c
  exact (componentsAtEquiv_map f x c).symm.trans
    ((congrArg _ (h x c)).trans (componentsAtEquiv_map g x c))

end Values

/-! ### Collapsing the image of a morphism -/

section Collapse

variable {J : Type v} [Category.{v} J] {Φ' Φ : J ⥤ Type u} (γ : Φ' ⟶ Φ)

/-- The functor of sets obtained from `Φ` by collapsing the image of `γ` to a base point, which is
added if the image is empty. -/
private def collapse : J ⥤ Type u where
  obj X := Quot fun a b : Option (Φ.obj X) ↦ a = none ∧ ∃ v, b = some (γ.app X v)
  map {X Y} f := ↾Quot.map (Option.map (Φ.map f)) (by
    rintro _ _ ⟨rfl, v, rfl⟩
    exact ⟨rfl, Φ'.map f v, congrArg some (NatTrans.naturality_apply γ f v).symm⟩)
  map_id X := by
    ext a
    obtain ⟨a | a, rfl⟩ := Quot.exists_rep a
    · rfl
    · exact congrArg (Quot.mk _ ∘ some) (ConcreteCategory.congr_hom (Φ.map_id X) a)
  map_comp f g := by
    ext a
    obtain ⟨a | a, rfl⟩ := Quot.exists_rep a
    · rfl
    · exact congrArg (Quot.mk _ ∘ some) (ConcreteCategory.congr_hom (Φ.map_comp f g) a)

private def collapseMk : Φ ⟶ collapse γ where
  app X := ↾fun a ↦ Quot.mk _ (some a)

private def collapsePoint (Ω : J ⥤ Type u) : Ω ⟶ collapse γ where
  app X := ↾fun _ ↦ Quot.mk _ none

private theorem collapseMk_eq_iff (X : J) (a : Φ.obj X) (Ω : J ⥤ Type u) (o : Ω.obj X) :
    (collapseMk γ).app X a = (collapsePoint γ Ω).app X o ↔ ∃ v, γ.app X v = a := by
  constructor
  · intro h
    let f : (collapse γ).obj X → Prop := Quot.lift
      (fun a : Option (Φ.obj X) ↦ a.elim True fun a ↦ ∃ v, γ.app X v = a) (by
        rintro _ _ ⟨rfl, v, rfl⟩
        exact propext ⟨fun _ ↦ ⟨v, rfl⟩, fun _ ↦ trivial⟩)
    exact (congrArg f h).mpr trivial
  · rintro ⟨v, rfl⟩
    exact (Quot.sound ⟨rfl, v, rfl⟩).symm

end Collapse

/-! ### Subobjects given by families of maps -/

section Family

variable {K : SSet.{u + 1}} [K.Quasicategory]

/-- **The subobject generated by a family of maps.** For a family of morphisms `g i : V i ⟶ P` of
diagrams of spaces there is a monomorphism `m : M ⟶ P` such that a morphism `n : N ⟶ P` factors
through `m` exactly when, at each vertex, the components in the image of `n` lie in the union of the
images of the `g i`. It is the pullback of the base point of the diagram of sets obtained from the
components of `P` by collapsing this union to a point. -/
private theorem exists_monomorphism_of_family {ι : Type w}
    (hC : IsCartesianFibration (arrowEndpoint ((ihom K).obj spaces.{u}) 1))
    {t : ((ihom K).obj spaces.{u}) _⦋0⦌} (ht : IsFinal _ t)
    {V : ι → ((ihom K).obj spaces.{u}) _⦋0⦌} {P : ((ihom K).obj spaces.{u}) _⦋0⦌}
    (g : ∀ i, Edge (V i) P) :
    letI : ((ihom K).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
    ∃ (M : ((ihom K).obj spaces.{u}) _⦋0⦌) (m : Edge M P), IsTruncatedMorphism (-1) m ∧
      ∀ (N : ((ihom K).obj spaces.{u}) _⦋0⦌) (n : HomotopyCategory.mk N ⟶ HomotopyCategory.mk P),
        (∃ k, k ≫ homMk m = n) ↔ ∀ x c, ∃ i v,
          (componentsAt x).map (homMk (g i)) v = (componentsAt x).map n c := by
  let : ((ihom K).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  choose a ha using fun i ↦ (functionSpaceVertexEquiv K spaces.{u}).surjective (V i)
  obtain rfl : (fun i ↦ functionSpaceVertexEquiv K spaces.{u} (a i)) = V := funext ha
  obtain ⟨b, rfl⟩ := (functionSpaceVertexEquiv K spaces.{u}).surjective P
  obtain ⟨t, rfl⟩ := (functionSpaceVertexEquiv K spaces.{u}).surjective t
  let G : Subfunctor (mapHomotopyCategory b ⋙ spacesπ₀) :=
    { obj := fun X ↦ {c | ∃ i v,
        spacesπ₀.map (homMk (functionSpaceEdgeValue (g i) (HomotopyCategory.objEquiv X))) v = c}
      map := fun {X Y} f ↦ by
        rintro _ ⟨i, v, rfl⟩
        obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
        refine ⟨i, spacesπ₀.map (homMk (e.map (a i))) v, ?_⟩
        have h := congrArg spacesπ₀.map (homMk_functionSpaceEdgeValue_naturality (g i) e)
        rw [Functor.map_comp, Functor.map_comp] at h
        exact ConcreteCategory.congr_hom h v }
  let γ := G.ι
  let Ψ := collapse γ
  obtain ⟨χ, hχ⟩ := exists_edge_setDiagram Ψ b (collapseMk γ)
  obtain ⟨τ, hτ⟩ := exists_edge_setDiagram Ψ t (collapsePoint γ _)
  let W (x : K _⦋0⦌) := (componentsAtEquiv (setDiagram Ψ) x).trans
    (discretePointEquiv (setDiagram_vertex Ψ x))
  have hWχ (x c) : W x ((componentsAt x).map (homMk χ) c) =
      (collapseMk γ).app (HomotopyCategory.mk x) (componentsAtEquiv b x c) :=
    (congrArg _ (componentsAtEquiv_map χ x c)).trans (hχ x _)
  have hWτ (x c) : W x ((componentsAt x).map (homMk τ) c) =
      (collapsePoint γ (mapHomotopyCategory t ⋙ spacesπ₀)).app (HomotopyCategory.mk x)
        (componentsAtEquiv t x c) :=
    (congrArg _ (componentsAtEquiv_map τ x c)).trans (hτ x _)
  have hiff (x : K _⦋0⦌) (c) (o) :
      (componentsAt x).map (homMk χ) c = (componentsAt x).map (homMk τ) o ↔
      ∃ i v, (componentsAt x).map (homMk (g i)) v = c := by
    rw [← (W x).injective.eq_iff, hWχ, hWτ]
    refine (collapseMk_eq_iff γ (HomotopyCategory.mk x) (componentsAtEquiv b x c)
      (mapHomotopyCategory t ⋙ spacesπ₀) (componentsAtEquiv t x o)).trans ?_
    constructor
    · rintro ⟨⟨_, i, v, rfl⟩, hv⟩
      obtain ⟨v, rfl⟩ := (componentsAtEquiv (a i) x).surjective v
      exact ⟨i, v, (componentsAtEquiv b x).injective ((componentsAtEquiv_map (g i) x v).trans hv)⟩
    · rintro ⟨i, v, hv⟩
      exact ⟨⟨_, i, componentsAtEquiv (a i) x v, rfl⟩,
        (componentsAtEquiv_map (g i) x v).symm.trans (congrArg _ hv)⟩
  have hT : IsTruncatedObject 0 (functionSpaceVertexEquiv K spaces.{u} (setDiagram Ψ)) :=
    isTruncatedObject_functionSpaceVertexEquiv _ (isTruncatedObject_setDiagram_vertex Ψ)
  obtain ⟨M, m, u, s, hs, hs'⟩ := exists_isPullbackSquare_isSquareWithSides hC χ τ
  refine ⟨M, m, hs.isTruncatedMorphism_left hs' (isTruncatedMorphism_neg_one_of_isFinal ht hT τ),
    fun N n ↦ ⟨?_, fun h ↦ ?_⟩⟩
  · rintro ⟨k, rfl⟩ x c
    refine (hiff x _ ((componentsAt x).map (k ≫ homMk u) c)).1 ?_
    have hsq := homMk_comp_eq_of_square hs'.left hs'.top hs'.bottom hs'.right
    have h₁ := Functor.map_comp_apply (componentsAt x) (k ≫ homMk m) (homMk χ) c
    have h₂ := Functor.map_comp_apply (componentsAt x) (k ≫ homMk u) (homMk τ) c
    rw [Category.assoc, hsq] at h₁
    rw [Category.assoc] at h₂
    exact h₁.symm.trans h₂
  · obtain ⟨q, h₁, h₀⟩ := ht.exists_hom N
    let ψ : HomotopyCategory.mk N ⟶ HomotopyCategory.mk _ := homMk (Edge.mk q h₁ h₀)
    obtain ⟨k, hk, -⟩ := hs.exists_hom hs'.left hs'.top hs'.bottom hs'.right n ψ
      (hom_setDiagram_ext fun x c ↦ by
        have h₁ := Functor.map_comp_apply (componentsAt x) n (homMk χ) c
        have h₂ := Functor.map_comp_apply (componentsAt x) ψ (homMk τ) c
        exact h₁.trans (((hiff x _ _).2 (h x c)).trans h₂.symm))
    exact ⟨k, hk⟩

end Family

/-! ### Maps between representable presheaves -/

section Yoneda

variable {C : SSet.{u}}

/-- The image of an edge `e : d ⟶ c` of `C` under the Yoneda embedding, a morphism `j(d) ⟶ j(c)` of
presheaves. -/
@[expose] def yonedaEdge {d c : C _⦋0⦌} (e : Edge d c) :
    (presheaves C).Edge (printedYonedaVertex d) (printedYonedaVertex c) :=
  Edge.map (X := SSet.uliftFunctor.{u + 1, u}.obj C) (x₀ := ULift.up d) (x₁ := ULift.up c)
    (Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq))
    (printedYonedaEmbedding C)

/-- The edge `yonedaEdge e` is the map `yonedaArrow` of HTT Definition 6.2.2.6. -/
theorem yonedaArrow_eq_yonedaEdge {d c : C _⦋0⦌} (e : Edge d c) :
    SiteSheaves.yonedaArrow (SSet.yonedaEquiv.symm e.edge) =
      SSet.yonedaEquiv.symm (yonedaEdge e).edge := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change (printedYonedaEmbedding C).app (op ⦋1⦌)
    (ULift.up (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))) = _
  rw [Equiv.apply_symm_apply]
  rfl

variable [C.Quasicategory]

/-- The Yoneda embedding is full on homotopy categories. -/
theorem exists_homMk_yonedaEdge_eq {d c : C _⦋0⦌}
    (g : (HomotopyCategory.mk (printedYonedaVertex d) : (presheaves C).HomotopyCategory) ⟶
      HomotopyCategory.mk (printedYonedaVertex c)) :
    ∃ e : Edge d c, homMk (yonedaEdge e) = g := by
  obtain ⟨ff⟩ := (printedYonedaEmbedding_isFullyFaithful (A := C)).ordinary
  have : (SSet.uliftFunctor.{u + 1, u}.obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 ‹_›
  let x : (SSet.uliftFunctor.{u + 1, u}.obj C) _⦋0⦌ := ULift.up d
  let y : (SSet.uliftFunctor.{u + 1, u}.obj C) _⦋0⦌ := ULift.up c
  obtain ⟨a, ha⟩ := exists_edge_of_homotopyCategory_hom
    (ff.preimage (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk y) g)
  let a' : (SSet.uliftFunctor.{u + 1, u}.obj C).Edge x y := a
  have ha' := ff.map_preimage (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk y) g
  rw [← ha] at ha'
  exact ⟨Edge.mk a'.edge.down (congrArg ULift.down a'.src_eq) (congrArg ULift.down a'.tgt_eq), ha'⟩

/-- The Yoneda embedding preserves and reflects commutative triangles. -/
theorem homMk_yonedaEdge_comp_iff {b d c : C _⦋0⦌} (f : Edge b d) (g : Edge d c) (h : Edge b c) :
    homMk (yonedaEdge f) ≫ homMk (yonedaEdge g) = homMk (yonedaEdge h) ↔
      homMk f ≫ homMk g = homMk h := by
  have : (SSet.uliftFunctor.{u + 1, u}.obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 ‹_›
  let l {a a' : C _⦋0⦌} (e : Edge a a') :
      Edge (X := SSet.uliftFunctor.{u + 1, u}.obj C) (ULift.up a) (ULift.up a') :=
    Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)
  have hl : homMk (l f) ≫ homMk (l g) = homMk (l h) ↔ homMk f ≫ homMk g = homMk h := by
    constructor
    · intro w
      obtain ⟨t⟩ :=
        LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq w
      exact HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk t.simplex.down
        (congrArg ULift.down t.d₂) (congrArg ULift.down t.d₀) (congrArg ULift.down t.d₁))
    · intro w
      obtain ⟨t⟩ :=
        LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq w
      exact HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (ULift.up t.simplex)
        (congrArg ULift.up t.d₂) (congrArg ULift.up t.d₀) (congrArg ULift.up t.d₁))
  rw [← hl]
  obtain ⟨ff⟩ := (printedYonedaEmbedding_isFullyFaithful (A := C)).ordinary
  let Y := mapHomotopyCategory (printedYonedaEmbedding C)
  exact ⟨fun w ↦ ff.map_injective ((Y.map_comp _ _).trans w),
    fun w ↦ (Y.map_comp _ _).symm.trans (congrArg Y.map w)⟩

/-- The class of `yonedaEdge e` depends only on the class of `e`. -/
theorem homMk_yonedaEdge_eq_of_homMk_eq {d c : C _⦋0⦌} {e e' : Edge d c}
    (h : homMk e = homMk e') : homMk (yonedaEdge e) = homMk (yonedaEdge e') := by
  have h₁ := (homMk_yonedaEdge_comp_iff e (Edge.id c) e).2 (by
    rw [HomotopyCategory.homMk_id, Category.comp_id])
  have h₂ := (homMk_yonedaEdge_comp_iff e (Edge.id c) e').2 (by
    rw [HomotopyCategory.homMk_id, Category.comp_id, h])
  exact h₁.symm.trans h₂

omit [C.Quasicategory] in
/-- Components of the value of a presheaf `F` at `d` are the morphisms `j(d) ⟶ F`. -/
private theorem exists_yonedaPoint (d : C _⦋0⦌) :
    ∃ p : (componentsAt (printedYonedaEvaluationVertex d)).obj
        (HomotopyCategory.mk (printedYonedaVertex d)),
      ∀ F : (presheaves C) _⦋0⦌, Function.Bijective
        fun g : (HomotopyCategory.mk (printedYonedaVertex d) : (presheaves C).HomotopyCategory) ⟶
          HomotopyCategory.mk F ↦ (componentsAt (printedYonedaEvaluationVertex d)).map g p := by
  obtain ⟨r⟩ := nonempty_corepresentableBy_printedYonedaVertex d
  refine ⟨r.homEquiv (𝟙 _), fun F ↦ ?_⟩
  have h : (fun g : (HomotopyCategory.mk (printedYonedaVertex d) :
      (presheaves C).HomotopyCategory) ⟶ HomotopyCategory.mk F ↦
        (componentsAt (printedYonedaEvaluationVertex d)).map g (r.homEquiv (𝟙 _))) = r.homEquiv :=
    funext fun g ↦ (r.homEquiv_eq g).symm
  exact h ▸ r.homEquiv.bijective

omit [C.Quasicategory] in
/-- Every vertex of the indexing shape of presheaves is the evaluation vertex of a vertex. -/
private theorem exists_printedYonedaEvaluationVertex_eq
    (x : (SSet.uliftFunctor.{u + 1, u}.obj C.op) _⦋0⦌) :
    ∃ d : C _⦋0⦌, printedYonedaEvaluationVertex d = x :=
  ⟨opObjEquiv x.down, congrArg ULift.up (Equiv.symm_apply_apply _ _)⟩

omit [C.Quasicategory] in
/-- **Effective epimorphisms of presheaves.** A morphism `f : F ⟶ G` of presheaves is an effective
epimorphism if every morphism from a representable presheaf to `G` lifts to `F`. -/
theorem isEffectiveEpimorphism_of_yoneda_lift {F G : (presheaves C) _⦋0⦌} (f : Edge F G)
    (h : ∀ (d : C _⦋0⦌) (g : (HomotopyCategory.mk (printedYonedaVertex d) :
      (presheaves C).HomotopyCategory) ⟶ HomotopyCategory.mk G), ∃ k, k ≫ homMk f = g) :
    IsEffectiveEpimorphism f := by
  refine isEffectiveEpimorphism_functorSpaces_of_forall f fun x ↦
    (isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀ _).2 fun c ↦ ?_
  obtain ⟨d, rfl⟩ := exists_printedYonedaEvaluationVertex_eq x
  obtain ⟨p, hp⟩ := exists_yonedaPoint d
  obtain ⟨g, hg⟩ := (hp G).2 c
  obtain ⟨k, rfl⟩ := h d g
  let S := componentsAt (printedYonedaEvaluationVertex d)
  have h₁ : S.map (homMk f) (S.map k p) = c :=
    (Functor.map_comp_apply S k (homMk f) p).symm.trans hg
  have h₂ : S.map (homMk f) (S.map k p) = mapπ₀ (spacesHom (f.map (evalAtVertex
      (printedYonedaEvaluationVertex d) spaces.{u}))).hom (S.map k p) := spacesπ₀_map_homMk _ _
  exact ⟨S.map k p, h₂.symm.trans h₁⟩

/-- The ∞-category of presheaves has the exactness properties of an ∞-topos. -/
private theorem connectivityAmbient_presheaves (C : SSet.{u}) [C.Quasicategory] :
    ConnectivityAmbient (presheaves C) :=
  (isInfinityTopos_of_iso_presheaves (Iso.refl (presheaves C))).connectivityAmbient

/-- **Factorization through a monomorphism of presheaves.** A morphism `e : F ⟶ G` factors through
the monomorphism `m : M ⟶ G` if its restriction to every representable presheaf over `F` does. -/
theorem exists_factorization_of_yoneda {M F G : (presheaves C) _⦋0⦌} {m : Edge M G}
    (hm : IsMonomorphism m)
    (e : (HomotopyCategory.mk F : (presheaves C).HomotopyCategory) ⟶ HomotopyCategory.mk G)
    (h : ∀ (d : C _⦋0⦌) (g : (HomotopyCategory.mk (printedYonedaVertex d) :
      (presheaves C).HomotopyCategory) ⟶ HomotopyCategory.mk F), ∃ k, k ≫ homMk m = g ≫ e) :
    ∃ k, k ≫ homMk m = e := by
  have hP := connectivityAmbient_presheaves C
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom e
  change Edge F G at e
  obtain ⟨Q, q, r, s, hs, hs'⟩ :=
    exists_isPullbackSquare_isSquareWithSides hP.isCartesianFibration e m
  have hq : IsEffectiveEpimorphism q := isEffectiveEpimorphism_of_yoneda_lift q fun d g ↦ by
    obtain ⟨k, hk⟩ := h d g
    obtain ⟨l, hl, -⟩ := hs.exists_hom hs'.left hs'.top hs'.bottom hs'.right g k hk.symm
    exact ⟨l, hl⟩
  have hq' : IsIso (homMk q) := hq.isIso_of_isTruncatedMorphism hP.exists_isInfinityColimit
    (hs.isTruncatedMorphism_left hs' hm) (𝟙 _) (Category.id_comp _)
  obtain ⟨j, hj, hj'⟩ := hq'
  refine ⟨j ≫ homMk r, ?_⟩
  rw [Category.assoc, ← homMk_comp_eq_of_square hs'.left hs'.top hs'.bottom hs'.right,
    ← Category.assoc, hj', Category.id_comp]
  rfl

end Yoneda

/-! ### Subobjects of representable presheaves -/

section Sieves

variable {C : SSet.{u}} [C.Quasicategory]

omit [C.Quasicategory] in
private theorem exists_overVertexEdge_eq (c : C _⦋0⦌)
    (f : (Δ[1] : SSet.{u}) ⟶ C) (hf : edgeVertex f 1 = c) :
    ∃ v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌,
      overVertexEdge c v = f := by
  refine ⟨(simplicialOvercategoryVertexEquiv (SSet.const c)).symm
    ⟨(simplicialJoinStdIso 0 0).hom ≫ f, ?_⟩, ?_⟩
  · have h : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
        stdSimplex.δ (0 : Fin 2) := by
      rw [simplicialJoinStdIso_inr 0 0]
      change _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
      congr 1; ext i; fin_cases i; rfl
    rw [← Category.assoc, h, edgeVertex_δ_zero, hf]
  · rw [overVertexEdge, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]

/-- A triangle with two given sides is a factorization in the homotopy category. -/
private theorem exists_triangle_iff {X : SSet.{v}} [X.Quasicategory] {a b c : X _⦋0⦌}
    (g : Edge b c) (h : Edge a c) :
    (∃ σ : (Δ[2] : SSet.{v}) ⟶ X, stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm g.edge ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm h.edge) ↔
      ∃ k : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b, k ≫ homMk g = homMk h := by
  constructor
  · rintro ⟨σ, h₀, h₁⟩
    obtain ⟨σ, rfl⟩ := SSet.yonedaEquiv.symm.surjective σ
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, EmbeddingLike.apply_eq_iff_eq] at h₀ h₁
    let k : Edge a b := Edge.mk (X.δ 2 σ)
      (((ConcreteCategory.congr_hom (X.δ_comp_δ (i := 1) (j := 1) le_rfl) σ)).trans
        ((congrArg (X.δ 1) h₁).trans h.src_eq))
      ((ConcreteCategory.congr_hom (X.δ_comp_δ (i := 0) (j := 1) (by decide)) σ).trans
        ((congrArg (X.δ 1) h₀).trans g.src_eq))
    exact ⟨homMk k, HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk σ rfl h₀ h₁)⟩
  · rintro ⟨k, hk⟩
    obtain ⟨k, rfl⟩ := exists_edge_of_homotopyCategory_hom k
    obtain ⟨t⟩ :=
      LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hk
    refine ⟨SSet.yonedaEquiv.symm t.simplex, ?_, ?_⟩ <;> rw [stdSimplex.δ_comp_yonedaEquiv_symm]
    · exact congrArg _ t.d₀
    · exact congrArg _ t.d₁

/-- A morphism `m : U ⟶ j(c)` of presheaves corresponds to a sieve `S` on `c` in the homotopy
category exactly when `S` consists of the classes of the edges `e : d ⟶ c` such that `j(e)` factors
through `m`. -/
theorem correspondsToSieve_iff {c : C _⦋0⦌} (S : Sieve (HomotopyCategory.mk c))
    {U : (presheaves C) _⦋0⦌} (m : Edge U (printedYonedaVertex c)) :
    SiteSheaves.CorrespondsToSieve (sieveEquivObjectSieve c S) (SSet.yonedaEquiv.symm m.edge) ↔
      ∀ (d : C _⦋0⦌) (e : Edge d c), S.arrows (homMk e) ↔
        ∃ k, k ≫ homMk m = homMk (yonedaEdge e) := by
  have key (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
      (∃ σ : (Δ[2] : SSet.{u + 1}) ⟶ presheaves C,
        stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm m.edge ∧
          stdSimplex.δ (1 : Fin 3) ≫ σ = SiteSheaves.yonedaArrow (overVertexEdge c v)) ↔
        ∃ k, k ≫ homMk m = homMk (yonedaEdge (overVertexEdgeStruct c v)) := by
    rw [← exists_triangle_iff m (yonedaEdge (overVertexEdgeStruct c v)),
      ← yonedaArrow_eq_yonedaEdge]
    have h : SSet.yonedaEquiv.symm (overVertexEdgeStruct c v).edge = overVertexEdge c v :=
      Equiv.symm_apply_apply _ _
    rw [h]
  constructor
  · rintro ⟨-, h⟩ d e
    obtain ⟨v, hv⟩ := exists_overVertexEdge_eq c (SSet.yonedaEquiv.symm e.edge) (by
      rw [← edge_δ_zero, Equiv.apply_symm_apply, e.tgt_eq])
    obtain rfl : (simplicialOvercategoryProjection (SSet.const c)).app (op ⦋0⦌) v = d := by
      rw [← overVertexEdge_source, hv, ← edge_δ_one, Equiv.apply_symm_apply, e.src_eq]
    obtain rfl : overVertexEdgeStruct c v = e := Edge.ext (by
      change SSet.yonedaEquiv (overVertexEdge c v) = _
      rw [hv, Equiv.apply_symm_apply])
    exact (h v).trans (key v)
  · intro h
    refine ⟨?_, fun v ↦ (h _ (overVertexEdgeStruct c v)).trans (key v).symm⟩
    rw [← edge_δ_zero, Equiv.apply_symm_apply, m.tgt_eq]

/-- **Existence of the subobject given by a sieve** (half of HTT Proposition 6.2.2.5). Every sieve
on an object `c` of `C` corresponds to a monomorphism `m : U ⟶ j(c)` of presheaves. -/
theorem exists_isMonomorphism_forall_iff {c : C _⦋0⦌} (S : Sieve (HomotopyCategory.mk c)) :
    ∃ (U : (presheaves C) _⦋0⦌) (m : Edge U (printedYonedaVertex c)), IsMonomorphism m ∧
      ∀ (d : C _⦋0⦌) (e : Edge d c), S.arrows (homMk e) ↔
        ∃ k, k ≫ homMk m = homMk (yonedaEdge e) := by
  have hP := connectivityAmbient_presheaves C
  have : (SSet.uliftFunctor.{u + 1, u}.obj C.op).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 quasicategory_op
  obtain ⟨t, ht⟩ := hP.exists_isFinal
  let ι := {p : Σ d : C _⦋0⦌, Edge d c // S.arrows (homMk p.2)}
  obtain ⟨U, m, hm, h⟩ := exists_monomorphism_of_family hP.isCartesianFibration ht
    (fun i : ι ↦ (yonedaEdge i.1.2 : (presheaves C).Edge _ _))
  refine ⟨U, m, hm, fun d e ↦ ?_⟩
  refine Iff.trans ?_ (h _ (homMk (yonedaEdge e))).symm
  constructor
  · exact fun he x c ↦ ⟨⟨⟨d, e⟩, he⟩, c, rfl⟩
  · intro h
    obtain ⟨p, hp⟩ := exists_yonedaPoint d
    obtain ⟨⟨⟨d', e'⟩, he'⟩, v, hv⟩ := h (printedYonedaEvaluationVertex d) p
    obtain ⟨g, rfl⟩ := (hp _).2 v
    obtain ⟨f, rfl⟩ := exists_homMk_yonedaEdge_eq g
    let T : (presheaves C).HomotopyCategory ⥤ Type u :=
      componentsAt (printedYonedaEvaluationVertex d)
    have h₀ : T.map (homMk (yonedaEdge f) ≫ homMk (yonedaEdge e')) p =
        T.map (homMk (yonedaEdge e')) (T.map (homMk (yonedaEdge f)) p) :=
      Functor.map_comp_apply T _ _ p
    have h₁ : homMk (yonedaEdge f) ≫ homMk (yonedaEdge e') = homMk (yonedaEdge e) :=
      (hp (printedYonedaVertex c)).1 (h₀.trans hv)
    rw [← (homMk_yonedaEdge_comp_iff f e' e).1 h₁]
    exact S.downward_closed he' _

/-- **Uniqueness of the subobject given by a sieve** (half of HTT Proposition 6.2.2.5). Let
`m : U ⟶ F` and `m' : U' ⟶ F` be monomorphisms of presheaves such that the same morphisms from
representable presheaves to `F` factor through them. Then they are equivalent over `F`. -/
theorem exists_iso_of_forall_iff {U U' F : (presheaves C) _⦋0⦌} {m : Edge U F} {m' : Edge U' F}
    (hm : IsMonomorphism m) (hm' : IsMonomorphism m')
    (h : ∀ (d : C _⦋0⦌) (g : (HomotopyCategory.mk (printedYonedaVertex d) :
      (presheaves C).HomotopyCategory) ⟶ HomotopyCategory.mk F),
        (∃ k, k ≫ homMk m = g) ↔ ∃ k, k ≫ homMk m' = g) :
    ∃ φ : (HomotopyCategory.mk U : (presheaves C).HomotopyCategory) ≅ HomotopyCategory.mk U',
      φ.hom ≫ homMk m' = homMk m := by
  obtain ⟨k, hk⟩ := exists_factorization_of_yoneda hm' (homMk m) fun d g ↦ (h d _).1 ⟨g, rfl⟩
  obtain ⟨l, hl⟩ := exists_factorization_of_yoneda hm (homMk m') fun d g ↦ (h d _).2 ⟨g, rfl⟩
  exact ⟨⟨k, l, hm.homMk_cancel (by rw [Category.assoc, hl, hk, Category.id_comp]),
    hm'.homMk_cancel (by rw [Category.assoc, hk, hl, Category.id_comp])⟩, hk⟩

end Sieves

end

end HigherToposTheory.SieveSubobjects
