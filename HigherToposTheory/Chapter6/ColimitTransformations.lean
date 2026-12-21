module

public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.CartesianTransformations
public import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import all HigherToposTheory.Chapter2.MinimalInnerFibrations
import all HigherToposTheory.Chapter5.FactorizationSystems
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter3.MarkedCartesianFibrations

/-!
# Transformations of colimit diagrams

Two tools for the monomorphism half of
[HTT Proposition 6.2.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=604).
A transformation of diagrams `K ⋆ Δ⁰ ⟶ C` is a map `K ⋆ Δ⁰ ⟶ Fun(Δ¹, C)`, as in
`IsCartesianTransformation`.

- `isIso_apex_of_isColimitDiagram`: let a transformation go between two colimit diagrams. If it
  is an equivalence at every vertex of `K`, then it is one at the cone point. The proof first
  moves the cone point of the source along the transformation. That gives a cone over the source
  diagram whose apex is the cone point of the target. A pointwise equivalence, checked with the
  shared criterion for pointwise isomorphisms, shows that this cone is homotopic to the target
  and hence a colimit. Both cones are then initial in the same undercategory, so the edge between
  them is an equivalence, and its image in `C` is the component at the cone point.
- `exists_isCartesianTransformation_of_apex`: if `C` has pullbacks, a diagram `d` and a morphism
  `f` into its cone point extend to a Cartesian transformation with target `d` and apex `f`.
  The inclusion of the cone point is right anodyne, so its maximal marking is marked anodyne,
  and the arrow quasicategory with its Cartesian edges marked lifts against it
  (HTT Proposition 3.1.1.6). With universal colimits of shape `K`, the source is again a colimit
  diagram (`exists_isCartesianTransformation_isColimitDiagram`, through HTT Lemma 6.1.3.3).

The private Book lemmas `stdSimplex_hom_ext` (`Chapter2/MinimalInnerFibrations`) and
`isIso_homMk_of_edge_eq` (`Chapter5/FactorizationSystems`) are reused through `import all`.
`curry_vertex` repeats the private lemma of that name in `Chapter5/FullFactorizationSystem`, and
`intervalMax` specializes its private `ordinalProductMap`. Importing that module would add more
than forty Book modules to the import closure, so the two are restated here.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace ColimitTransformation

/-- The vertex `i` of `Δ[1]`. -/
private abbrev iv (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

/-- The maximum `Δ[1] ⊗ Δ[1] ⟶ Δ[1]`. -/
private def intervalMax : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app d := TypeCat.ofHom fun z : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj d ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ max ((stdSimplex.objEquiv z.1).toOrderHom i)
          ((stdSimplex.objEquiv z.2).toOrderHom i),
        fun _ _ h ↦ max_le_max ((stdSimplex.objEquiv z.1).toOrderHom.monotone h)
          ((stdSimplex.objEquiv z.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := by
    ext z
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    rfl

private theorem intervalMax_app_vertex {X : SSet.{u}} (f g : X ⟶ Δ[1]) (v : X _⦋0⦌) :
    (lift f g ≫ intervalMax).app _ v =
      stdSimplex.obj₀Equiv.symm (max (stdSimplex.obj₀Equiv (f.app _ v))
        (stdSimplex.obj₀Equiv (g.app _ v))) := by
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

private theorem const_app_vertex {X Y : SSet.{u}} (y : Y _⦋0⦌) (v : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app _ v = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  have : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by ext i; fin_cases i; rfl
  rw [this, op_id, CategoryTheory.Functor.map_id]; rfl

private theorem lift_const_zero_intervalMax {X : SSet.{u}} (g : X ⟶ Δ[1]) :
    lift (SSet.const (iv 0)) g ≫ intervalMax = g := by
  apply stdSimplex_hom_ext
  intro v
  rw [intervalMax_app_vertex, const_app_vertex, Equiv.apply_symm_apply]
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  exact max_eq_right (Fin.zero_le _)

private theorem lift_intervalMax_const_zero {X : SSet.{u}} (g : X ⟶ Δ[1]) :
    lift g (SSet.const (iv 0)) ≫ intervalMax = g := by
  apply stdSimplex_hom_ext
  intro v
  rw [intervalMax_app_vertex, const_app_vertex, Equiv.apply_symm_apply]
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  exact max_eq_left (Fin.zero_le _)

private theorem lift_const_one_intervalMax {X : SSet.{u}} (g : X ⟶ Δ[1]) :
    lift (SSet.const (iv 1)) g ≫ intervalMax = SSet.const (iv 1) := by
  apply stdSimplex_hom_ext
  intro v
  rw [intervalMax_app_vertex, const_app_vertex, Equiv.apply_symm_apply]
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  exact max_eq_left (Fin.le_last _)

private theorem lift_intervalMax_const_one {X : SSet.{u}} (g : X ⟶ Δ[1]) :
    lift g (SSet.const (iv 1)) ≫ intervalMax = SSet.const (iv 1) := by
  apply stdSimplex_hom_ext
  intro v
  rw [intervalMax_app_vertex, const_app_vertex, Equiv.apply_symm_apply]
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  exact max_eq_right (Fin.le_last _)

private theorem app_app {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X _⦋0⦌) :
    g.app _ (f.app _ x) = (f ≫ g).app _ x :=
  rfl

private theorem stdSimplex_map_eq_const (f : ⦋0⦌ ⟶ ⦋1⦌) :
    stdSimplex.map f = (SSet.const (iv (f.toOrderHom 0)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply stdSimplex.ext
  intro i
  fin_cases i
  rfl

/-- The collapse `K ⋆ Δ⁰ ⟶ Δ[1]`, sending `K` to `0` and the cone point to `1`. -/
private def coneCollapse (K : SSet.{u}) : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from K ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    (simplicialJoinStdIso 0 0).hom

/-- The collapse `K ⋆ Δ¹ ⟶ Δ[1]`, sending `K` to `0` and `Δ¹` identically. -/
private def coneCollapse₁ (K : SSet.{u}) : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from K ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
    (simplicialJoinStdIso 0 1).hom ≫ (stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) : Δ[2] ⟶ Δ[1])

private theorem coneCollapse_inl (K : SSet.{u}) :
    simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ coneCollapse K = SSet.const (iv 0) := by
  rw [coneCollapse, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    simplicialJoinStdIso_inl, stdSimplex_map_eq_const, SSet.comp_const]
  rfl

private theorem coneCollapse_inr (K : SSet.{u}) :
    simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ coneCollapse K = SSet.const (iv 1) := by
  rw [coneCollapse, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
    simplicialJoinStdIso_inr, stdSimplex_map_eq_const]
  rfl

private theorem coneCollapse₁_inl (K : SSet.{u}) :
    simplicialJoinInl K (Δ[1] : SSet.{u}) ≫ coneCollapse₁ K = SSet.const (iv 0) := by
  rw [coneCollapse₁, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInl _ _), simplicialJoinStdIso_inl, ← Functor.map_comp,
    stdSimplex_map_eq_const, SSet.comp_const]
  rfl

private theorem coneCollapse₁_inr (K : SSet.{u}) :
    simplicialJoinInr K (Δ[1] : SSet.{u}) ≫ coneCollapse₁ K = 𝟙 (Δ[1] : SSet.{u}) := by
  rw [coneCollapse₁, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
    ← Category.assoc, simplicialJoinStdIso_inr, ← Functor.map_comp, ← stdSimplex.map_id]
  congr 1
  ext i
  fin_cases i <;> rfl

private theorem coneCollapse₁_δ_one (K : SSet.{u}) :
    simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ coneCollapse₁ K =
      SSet.const (iv 0) := by
  apply stdSimplex_hom_ext
  intro v
  rcases simplicialJoin_vertex_mem_range K Δ[0] v with ⟨k, rfl⟩ | ⟨w, rfl⟩
  · rw [app_app, app_app, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      coneCollapse₁_inl, ← app_app, ← app_app]
    rfl
  · rw [app_app, app_app, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      coneCollapse₁_inr, Category.comp_id, stdSimplex.δ_one_eq_const, const_app_vertex,
      SSet.comp_const, const_app_vertex]

private theorem coneCollapse₁_δ_zero (K : SSet.{u}) :
    simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ coneCollapse₁ K =
      coneCollapse K := by
  apply stdSimplex_hom_ext
  intro v
  rcases simplicialJoin_vertex_mem_range K Δ[0] v with ⟨k, rfl⟩ | ⟨w, rfl⟩
  · rw [app_app, app_app, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      coneCollapse₁_inl, coneCollapse_inl, Category.id_comp]
  · rw [app_app, app_app, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      coneCollapse₁_inr, Category.comp_id, stdSimplex.δ_zero_eq_const, const_app_vertex,
      coneCollapse_inr, const_app_vertex]

/-- A constant edge represents an isomorphism of the homotopy category. -/
private theorem isIso_homMk_const {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) {a b : C _⦋0⦌}
    (e : C.Edge a b) (he : e.edge = SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ C)) :
    IsIso (SSet.HomotopyCategory.homMk e) := by
  have hσ : SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ C) = (SSet.Edge.id x).edge := by
    change C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = C.map (SimplexCategory.σ 0).op x
    have hMap : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by
      ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
    rw [hMap]
  apply isIso_homMk_of_edge_eq (SSet.Edge.id x) e (by rw [he, hσ])
  rw [SSet.HomotopyCategory.homMk_id]
  infer_instance

private theorem curry_vertex {A K C : SSet.{u}} (F : A ⊗ K ⟶ C) (x : K _⦋0⦌) :
    (SSet.functionSpaceVertexEquiv A C).symm ((curry F).app (op ⦋0⦌) x) =
      lift (𝟙 A) (SSet.const x) ≫ F := by
  have hx : SSet.yonedaEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) = x :=
    SSet.yonedaEquiv_const _
  apply (SSet.functionSpaceVertexEquiv A C).injective
  rw [Equiv.apply_symm_apply, ← hx, ← SSet.yonedaEquiv_comp, ← curry_natural_left,
    SSet.functionSpaceVertexEquiv, Equiv.trans_apply, Equiv.trans_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curryHomEquiv'_apply, curry',
    ← curry_natural_left]
  rw [hx]
  congr 2

private theorem arrowVertexEdge_edge {C : SSet.{u}} (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    (arrowVertexEdge v).edge = SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u}))
      (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫ uncurry (SSet.yonedaEquiv.symm v)) :=
  rfl

private theorem isInfinityColimit_of_isColimitDiagram {K C : SSet.{u}} {d : K ⟶ C}
    {f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hf : simplicialJoinInl K Δ[0] ≫ f = d)
    (h : IsColimitDiagram f) :
    IsInfinityColimit d ((simplicialUndercategoryVertexEquiv d).symm ⟨f, hf⟩) := by
  subst hf
  exact h

end ColimitTransformation

open ColimitTransformation in
/-- **Uniqueness of colimits along a transformation.** Let `α : K ⋆ Δ⁰ ⟶ Fun(Δ¹, C)` be a
transformation between two colimit diagrams in a quasicategory `C`, its source
`α ≫ arrowEndpoint C 0` and its target `α ≫ arrowEndpoint C 1`. If the component of `α` at every
vertex of `K` is an equivalence, then so is its component at the cone point. -/
theorem isIso_apex_of_isColimitDiagram {K C : SSet.{u}} [C.Quasicategory]
    (α : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h₀ : IsColimitDiagram (α ≫ arrowEndpoint C 0))
    (h₁ : IsColimitDiagram (α ≫ arrowEndpoint C 1))
    (hK : ∀ k : K _⦋0⦌, IsIso (SSet.HomotopyCategory.homMk
      (arrowVertexEdge ((simplicialJoinInl K Δ[0] ≫ α).app (op ⦋0⦌) k)))) :
    IsIso (SSet.HomotopyCategory.homMk
      (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ α)))) := by
  let P := simplicialJoin K (Δ[0] : SSet.{u})
  let A : (Δ[1] : SSet.{u}) ⊗ P ⟶ C := uncurry α
  have hev (i : Fin 2) : α ≫ arrowEndpoint C i = lift (SSet.const (iv i)) (𝟙 P) ≫ A := by
    have h := LeanFormalizations.Quasicategories.curry_arrowEndpoint i A
    rw [curry_uncurry] at h
    exact h
  let t₁ := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})
  let ε := coneCollapse K
  let β : P ⟶ C := lift ε (𝟙 P) ≫ A
  let d₀ := simplicialJoinInl K Δ[0] ≫ α ≫ arrowEndpoint C 0
  have hβ : simplicialJoinInl K Δ[0] ≫ β = d₀ := by
    dsimp only [β, d₀]
    rw [hev 0, comp_lift_assoc, comp_lift_assoc, coneCollapse_inl, Category.comp_id,
      SSet.comp_const]
  -- Step 1: `β` is a colimit diagram, being homotopic to the target.
  have hβc : IsColimitDiagram β := by
    let Γ : P ⊗ (Δ[1] : SSet.{u}) ⟶ C :=
      lift (lift (fst P Δ[1] ≫ ε) (snd P Δ[1]) ≫ intervalMax) (fst P Δ[1]) ≫ A
    have hΓ (i : Fin 2) : lift (𝟙 P) (SSet.const (iv i)) ≫ Γ =
        lift (lift ε (SSet.const (iv i)) ≫ intervalMax) (𝟙 P) ≫ A := by
      dsimp only [Γ]
      simp only [comp_lift_assoc, lift_fst_assoc, lift_snd, lift_fst, Category.id_comp]
    let e : ((ihom P).obj C) _⦋1⦌ := SSet.yonedaEquiv (curry Γ)
    have hδ₁ : ((ihom P).obj C).δ 1 e = (curry Γ).app _ (iv 0) := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const]
    have hδ₀ : ((ihom P).obj C).δ 0 e = (curry Γ).app _ (iv 1) := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const]
    have hsrc : ((ihom P).obj C).δ 1 e = SSet.functionSpaceVertexEquiv P C β := by
      rw [← Equiv.symm_apply_eq, hδ₁, curry_vertex]
      rw [hΓ, lift_intervalMax_const_zero]
    have htgt : ((ihom P).obj C).δ 0 e =
        SSet.functionSpaceVertexEquiv P C (α ≫ arrowEndpoint C 1) := by
      rw [← Equiv.symm_apply_eq, hδ₀, curry_vertex]
      rw [hΓ, lift_intervalMax_const_one, hev 1]
    have hEval (a : P _⦋0⦌) :
        curry Γ ≫ LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation P C a =
          lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u})) ≫ Γ := by
      dsimp only [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation]
      rw [comp_lift_assoc, Category.comp_id, SSet.comp_const,
        show lift (SSet.const a) (curry Γ) = lift (SSet.const a) (𝟙 _) ≫ (P ◁ curry Γ) by
          rw [lift_whiskerLeft, Category.id_comp],
        Category.assoc, whiskerLeft_curry_ihom_ev_app]
    have hiso : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' e)) := by
      rw [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff]
      intro a
      have hedge : ((SSet.Edge.mk' e).map
          (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation P C a)).edge =
          SSet.yonedaEquiv
            (lift (lift (SSet.const a ≫ ε) (𝟙 _) ≫ intervalMax) (SSet.const a) ≫ A) := by
        rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, ← SSet.yonedaEquiv_comp, hEval]
        congr 1
      rcases simplicialJoin_vertex_mem_range K Δ[0] a with ⟨k, rfl⟩ | ⟨w, rfl⟩
      · have hε : (SSet.const ((simplicialJoinInl K Δ[0]).app _ k) : (Δ[1] : SSet.{u}) ⟶ P) ≫ ε =
            SSet.const (iv 0) := by
          rw [← SSet.const_comp, Category.assoc, coneCollapse_inl, SSet.comp_const]
        rw [hε, lift_const_zero_intervalMax] at hedge
        refine isIso_homMk_of_edge_eq _ _ ?_ (hK k)
        have hv : SSet.yonedaEquiv.symm ((simplicialJoinInl K Δ[0] ≫ α).app _ k) =
            SSet.const ((simplicialJoinInl K Δ[0]).app _ k) ≫ α := by
          rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
          rfl
        rw [hedge, arrowVertexEdge_edge, hv, uncurry_natural_left, ← Category.assoc,
          lift_whiskerLeft, SSet.comp_const]
      · have hε : (SSet.const ((simplicialJoinInr K Δ[0]).app _ w) : (Δ[1] : SSet.{u}) ⟶ P) ≫ ε =
            SSet.const (iv 1) := by
          rw [← SSet.const_comp, Category.assoc, coneCollapse_inr, SSet.comp_const]
        rw [hε, lift_const_one_intervalMax] at hedge
        let g' : (Δ[0] : SSet.{u}) ⟶ C :=
          lift (SSet.const (iv 1)) (SSet.const ((simplicialJoinInr K Δ[0]).app _ w)) ≫ A
        refine isIso_homMk_const (SSet.yonedaEquiv g') _ ?_
        rw [hedge]
        congr 1
        have hg : (SSet.const (SSet.yonedaEquiv g') : (Δ[1] : SSet.{u}) ⟶ C) = t₁ ≫ g' := by
          conv_rhs => rw [← SSet.yonedaEquiv.symm_apply_apply g', SSet.yonedaEquiv_symm_zero]
          rw [SSet.comp_const]
        rw [hg]
        dsimp only [g']
        rw [comp_lift_assoc, SSet.comp_const, SSet.comp_const]
    have hhom : AreHomotopic β (α ≫ arrowEndpoint C 1) :=
      (areHomotopic_iff_exists_equivalenceEdge β _).2 ⟨e,
        by rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]; exact hsrc,
        by rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]; exact htgt, hiso⟩
    exact (isColimitDiagram_iff_of_areHomotopic hhom).2 h₁
  -- Step 2: an edge of `C_{d₀/}` from the source to `β` whose image in `C` is the apex component.
  let m : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ P :=
    simplicialJoinBifunctor.map (𝟙 K ×ₘ t₁)
  let Θ : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ C := lift (coneCollapse₁ K) m ≫ A
  have hΘl : simplicialJoinInl K Δ[1] ≫ Θ = d₀ := by
    dsimp only [Θ, d₀, m]
    rw [hev 0, comp_lift_assoc, coneCollapse₁_inl, simplicialJoinInl_naturality, Category.id_comp,
      comp_lift_assoc, Category.comp_id, SSet.comp_const]
  have hΘ₀ : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ Θ =
      α ≫ arrowEndpoint C 0 := by
    dsimp only [Θ, m]
    rw [hev 0, comp_lift_assoc, coneCollapse₁_δ_one, ← Functor.map_comp, prod_comp,
      Category.comp_id, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ (1 : Fin 2) ≫ t₁) (𝟙 _),
      ← prod_id, CategoryTheory.Functor.map_id]
  have hΘ₁ : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ Θ = β := by
    dsimp only [Θ, m, β]
    rw [comp_lift_assoc, coneCollapse₁_δ_zero, ← Functor.map_comp, prod_comp,
      Category.comp_id, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ (0 : Fin 2) ≫ t₁) (𝟙 _),
      ← prod_id, CategoryTheory.Functor.map_id]
  have hΘr : simplicialJoinInr K Δ[1] ≫ Θ =
      lift (𝟙 (Δ[1] : SSet.{u})) (t₁ ≫ simplicialJoinInr K Δ[0]) ≫ A := by
    dsimp only [Θ, m]
    rw [comp_lift_assoc, coneCollapse₁_inr, simplicialJoinInr_naturality]
  have : (simplicialUndercategory d₀).Quasicategory := quasicategory_simplicialUndercategory d₀
  let θ := (simplicialUndercategoryHomEquiv d₀ Δ[1]).symm ⟨Θ, hΘl⟩
  let ψ₀ := (simplicialUndercategoryVertexEquiv d₀).symm ⟨α ≫ arrowEndpoint C 0, rfl⟩
  let ψ₁ := (simplicialUndercategoryVertexEquiv d₀).symm ⟨β, hβ⟩
  have hend (i : Fin 2) (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
      (hf : simplicialJoinInl K Δ[0] ≫ f = d₀)
      (hi : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i) ≫ Θ = f) :
      (simplicialUndercategory d₀).δ i (SSet.yonedaEquiv θ) =
        (simplicialUndercategoryVertexEquiv d₀).symm ⟨f, hf⟩ := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, simplicialUndercategoryVertexEquiv_symm_apply]
    congr 1
    apply (simplicialUndercategoryHomEquiv d₀ Δ[0]).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    exact hi
  have hs₀ := hend 1 (α ≫ arrowEndpoint C 0) rfl hΘ₀
  have hs₁ := hend 0 β hβ hΘ₁
  let E : (simplicialUndercategory d₀).Edge ψ₀ ψ₁ := SSet.Edge.mk (SSet.yonedaEquiv θ) hs₀ hs₁
  obtain ⟨hI₀⟩ := (IsInfinityColimit.isHInitial h₀).isInitial_homotopyCategory
  obtain ⟨hI₁⟩ := (IsInfinityColimit.isHInitial
    (isInfinityColimit_of_isColimitDiagram hβ hβc)).isInitial_homotopyCategory
  have hE : IsIso (SSet.HomotopyCategory.homMk E) := by
    rw [hI₀.hom_ext (SSet.HomotopyCategory.homMk E) (hI₀.uniqueUpToIso hI₁).hom]
    infer_instance
  let ρ := simplicialUndercategoryProjection d₀
  have hρ : IsIso (SSet.HomotopyCategory.homMk (E.map ρ)) :=
    Functor.map_isIso (SSet.hoFunctor.map ρ).toFunctor (SSet.HomotopyCategory.homMk E)
  refine isIso_homMk_of_edge_eq _ _ ?_ hρ
  change ρ.app _ (SSet.yonedaEquiv θ) = _
  rw [← SSet.yonedaEquiv_comp, simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply,
    hΘr, arrowVertexEdge_edge, Equiv.symm_apply_apply, uncurry_natural_left, ← Category.assoc,
    lift_whiskerLeft]

/-- **Pulling a cone back along a map into its cone point.** Let `C` admit pullbacks, let
`d : K ⋆ Δ⁰ ⟶ C` be any diagram, and let `f` be a morphism of `C` (a vertex of `Fun(Δ¹, C)`)
whose target is the cone point of `d`. Then there is a Cartesian transformation
`β : K ⋆ Δ⁰ ⟶ Fun(Δ¹, C)` with target `d` whose component at the cone point is `f`. Its source is
the pullback of `d` along `f`. -/
theorem exists_isCartesianTransformation_of_apex {K C : SSet.{u}} [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1))
    (d : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (f : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hf : f ≫ arrowEndpoint C 1 = simplicialJoinInr K Δ[0] ≫ d) :
    ∃ β : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      IsCartesianTransformation β ∧ β ≫ arrowEndpoint C 1 = d ∧
        simplicialJoinInr K Δ[0] ≫ β = f := by
  let i := simplicialJoinInr K (Δ[0] : SSet.{u})
  have hi : MarkedSSet.markedAnodyne (MarkedSSet.sharp.map i) :=
    MarkedSSet.markedAnodyne_sharp_map_of_rightAnodyne
      (LeanFormalizations.Quasicategories.rightAnodyneExtensions_simplicialJoinInr_point K)
  have : HasLiftingProperty (MarkedSSet.sharp.map i)
      (MarkedSSet.naturalHom (arrowEndpoint C 1) hp) :=
    MarkedSSet.rlp_markedAnodyne_naturalHom hp _ hi
  let top : MarkedSSet.sharp.obj (Δ[0] : SSet.{u}) ⟶ MarkedSSet.natural (arrowEndpoint C 1) hp :=
    ⟨f, fun {e} _ ↦ MarkedSSet.comp_vertex_mem (MarkedSSet.natural (arrowEndpoint C 1) hp) e f⟩
  let sq : CommSq top (MarkedSSet.sharp.map i) (MarkedSSet.naturalHom (arrowEndpoint C 1) hp)
      (MarkedSSet.sharp.map d) :=
    ⟨MarkedSSet.hom_ext hf⟩
  let β : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C := sq.lift.hom
  refine ⟨β, ?_, congrArg MarkedSSet.Hom.hom sq.fac_right,
    congrArg MarkedSSet.Hom.hom sq.fac_left⟩
  exact (isCartesianTransformation_iff_cartesianEdges β).2 fun e ↦ sq.lift.map_mem (e := e) trivial

/-- With universal colimits of shape `K`, the source of the Cartesian transformation of
`exists_isCartesianTransformation_of_apex` is again a colimit diagram when `d` is one. -/
theorem exists_isCartesianTransformation_isColimitDiagram {K C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape K C) (hColim : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    {d : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hd : IsColimitDiagram d)
    (f : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hf : f ≫ arrowEndpoint C 1 = simplicialJoinInr K Δ[0] ≫ d) :
    ∃ β : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      IsCartesianTransformation β ∧ β ≫ arrowEndpoint C 1 = d ∧
        simplicialJoinInr K Δ[0] ≫ β = f ∧ IsColimitDiagram (β ≫ arrowEndpoint C 0) := by
  obtain ⟨β, hβ, h₁, h₂⟩ := exists_isCartesianTransformation_of_apex hU.1 d f hf
  refine ⟨β, hβ, h₁, h₂, ?_⟩
  exact (hasUniversalColimitsOfShape_iff_cartesianTransformation hU.1 hColim).1 hU β hβ
    (h₁ ▸ hd)

end

end HigherToposTheory
