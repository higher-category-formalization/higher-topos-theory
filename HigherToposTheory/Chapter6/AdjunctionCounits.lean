module

public import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
public import HigherToposTheory.Chapter6.ArrowSquares
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy

import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter5.LocalizationColimits
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty

/-!
# Components of natural transformations and the counit of an adjunction

- `homEdge H x`: the component at `x` of a natural transformation `H`, as an edge.
- `exists_homotopy_comp`, `exists_homotopy_inverse`, `homotopyPrecomp`, `homotopyPostcomp`:
  compositions of natural transformations and their components.
- `areHomotopic_of_homotopy`: a natural transformation whose components are equivalences is an
  equivalence of functors.
- `exists_counit`: a unit transformation has a counit transformation. The triangle identity for the
  left adjoint holds in the homotopy category, and the components of the counit are universal there.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison
  (evaluatedEdge compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

namespace SliceClassification

/-! ### Components of natural transformations -/

section Homotopies

variable {K Y : SSet.{u}}

/-- The component of a natural transformation at a vertex. -/
abbrev homEdge {f g : K ⟶ Y} (H : SSet.Homotopy f g) (x : K _⦋0⦌) :
    Edge (f.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) x) :=
  Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x

theorem homEdge_yoneda {f g : K ⟶ Y} (H : SSet.Homotopy f g) (x : K _⦋0⦌) :
    SSet.yonedaEquiv.symm (homEdge H x).edge = lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h :=
  simplicialHomotopy_component_yoneda H x

private theorem nonempty_compStruct_homEdge {f g h : K ⟶ Y} {H₁ : SSet.Homotopy f g}
    {H₂ : SSet.Homotopy g h} {H₃ : SSet.Homotopy f h}
    (t : Edge.CompStruct ((functorSimplicialSetEdgeEquiv f g).symm H₁)
      ((functorSimplicialSetEdgeEquiv g h).symm H₂) ((functorSimplicialSetEdgeEquiv f h).symm H₃))
    (x : K _⦋0⦌) : homMk (homEdge H₁ x) ≫ homMk (homEdge H₂ x) = homMk (homEdge H₃ x) := by
  let T := functorSimplicialSetSimplexEquiv K Y ⦋2⦌ t.simplex
  have hT (i : Fin 3) (s : (functorSimplicialSet K Y) _⦋1⦌) (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ Y)
      (h : (functorSimplicialSet K Y).δ i t.simplex = s)
      (hs : s = (functorSimplicialSetSimplexEquiv K Y ⦋1⦌).symm H) :
      (K ◁ stdSimplex.δ i) ≫ T = H := by
    have := functorSimplicialSetSimplexEquiv_naturality K Y (SimplexCategory.δ i) t.simplex
    refine this.symm.trans ?_
    change functorSimplicialSetSimplexEquiv K Y ⦋1⦌ ((functorSimplicialSet K Y).δ i t.simplex) = H
    rw [h, hs, Equiv.apply_symm_apply]
  exact HomotopyCategory.homMk_comp_homMk (simplicialHomotopy_components_compStruct x T H₁ H₂ H₃
    (hT 2 _ _ t.d₂ rfl) (hT 0 _ _ t.d₀ rfl) (hT 1 _ _ t.d₁ rfl))

/-- Natural transformations between functors into a quasicategory can be composed. -/
theorem exists_homotopy_comp [Y.Quasicategory] {f g h : K ⟶ Y} (H₁ : SSet.Homotopy f g)
    (H₂ : SSet.Homotopy g h) : ∃ H₃ : SSet.Homotopy f h,
      ∀ x, homMk (homEdge H₁ x) ≫ homMk (homEdge H₂ x) = homMk (homEdge H₃ x) := by
  have := functorSimplicialSet_quasicategory K Y
  obtain ⟨e, he⟩ := exists_homMk_eq (homMk ((functorSimplicialSetEdgeEquiv f g).symm H₁) ≫
    homMk ((functorSimplicialSetEdgeEquiv g h).symm H₂))
  obtain ⟨H₃, rfl⟩ := (functorSimplicialSetEdgeEquiv f h).symm.surjective e
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq he.symm
  exact ⟨H₃, nonempty_compStruct_homEdge t⟩

/-- The class of the component of an edge of the functor quasicategory. -/
private theorem isIso_homMk_of_homEdge [Y.Quasicategory] {f g : K ⟶ Y} (H : SSet.Homotopy f g)
    (h : ∀ x, IsIso (homMk (homEdge H x))) :
    IsIso (homMk ((functorSimplicialSetEdgeEquiv f g).symm H)) := by
  refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff
    (P := K) (Q := Y) _).2 fun x ↦ ?_
  let e := (functorSimplicialSetEdgeEquiv f g).symm H
  have he : (e.map (evalAtVertex x Y)).edge = (homEdge H x).edge := by
    apply SSet.yonedaEquiv.symm.injective
    refine Eq.trans ?_ (homEdge_yoneda H x).symm
    refine (SSet.yonedaEquiv_symm_comp (X := (ihom K).obj Y) e.edge (evalAtVertex x Y)).symm.trans
      ((comp_evalAtVertex x _).trans (congrArg (lift (SSet.const x) (𝟙 _) ≫ ·) ?_))
    exact Equiv.apply_symm_apply (functorSimplicialSetSimplexEquiv K Y ⦋1⦌) H.h
  have key {a b a' b' : Y _⦋0⦌} (e : Edge a b) (e' : Edge a' b') (h : e.edge = e'.edge)
      (he : IsIso (homMk e')) : IsIso (homMk e) := by
    obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg (Y.δ 1) h).trans e'.src_eq)
    obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg (Y.δ 0) h).trans e'.tgt_eq)
    rwa [Edge.ext h]
  exact key _ _ he (h x)

/-- A natural transformation which is pointwise invertible has an inverse. -/
theorem exists_homotopy_inverse [Y.Quasicategory] {f g : K ⟶ Y} (H : SSet.Homotopy f g)
    (h : ∀ x, IsIso (homMk (homEdge H x))) : ∃ H' : SSet.Homotopy g f,
      ∀ x, homMk (homEdge H x) ≫ homMk (homEdge H' x) = 𝟙 _ := by
  have := functorSimplicialSet_quasicategory K Y
  have hi := isIso_homMk_of_homEdge H h
  obtain ⟨e, he⟩ := exists_homMk_eq (inv (homMk ((functorSimplicialSetEdgeEquiv f g).symm H)))
  obtain ⟨H', rfl⟩ := (functorSimplicialSetEdgeEquiv g f).symm.surjective e
  refine ⟨H', fun x ↦ ?_⟩
  obtain ⟨H₃, h₃⟩ := (functorSimplicialSetEdgeEquiv f f).symm.surjective (Edge.id _)
  have h₁ : homMk (homEdge H x) ≫ homMk (homEdge H' x) = homMk (homEdge H₃ x) := by
    obtain ⟨t⟩ := compStruct_of_homMk_comp_eq
      (show homMk ((functorSimplicialSetEdgeEquiv f g).symm H) ≫
        homMk ((functorSimplicialSetEdgeEquiv g f).symm H') =
          homMk ((functorSimplicialSetEdgeEquiv f f).symm H₃) by
        rw [he, h₃, IsIso.hom_inv_id, HomotopyCategory.homMk_id])
    exact nonempty_compStruct_homEdge t x
  have h₂ : homMk (homEdge H₃ x) ≫ homMk (homEdge H x) = homMk (homEdge H x) := by
    obtain ⟨t⟩ := compStruct_of_homMk_comp_eq
      (show homMk ((functorSimplicialSetEdgeEquiv f f).symm H₃) ≫
        homMk ((functorSimplicialSetEdgeEquiv f g).symm H) =
          homMk ((functorSimplicialSetEdgeEquiv f g).symm H) by
        rw [h₃, HomotopyCategory.homMk_id, Category.id_comp])
    exact nonempty_compStruct_homEdge t x
  have := h x
  rw [h₁, ← cancel_mono (homMk (homEdge H x)), h₂, Category.id_comp]

/-- A natural transformation which is pointwise invertible is a homotopy. -/
theorem areHomotopic_of_homotopy [Y.Quasicategory] {f g : K ⟶ Y} (H : SSet.Homotopy f g)
    (h : ∀ x, IsIso (homMk (homEdge H x))) : AreHomotopic f g := by
  rw [areHomotopic_iff_exists_equivalenceEdge]
  let e := (functorSimplicialSetEdgeEquiv f g).symm H
  have := functorSimplicialSet_quasicategory K Y
  exact ⟨e.edge, e.src_eq, e.tgt_eq, isIso_homMk_of_edge_eq e (Edge.mk' e.edge) rfl
    (isIso_homMk_of_homEdge H h)⟩

/-- Restriction of a natural transformation along a functor. -/
@[expose] def homotopyPrecomp {L : SSet.{u}} (k : L ⟶ K) {f g : K ⟶ Y} (H : SSet.Homotopy f g) :
    SSet.Homotopy (k ≫ f) (k ≫ g) where
  h := (k ▷ (Δ[1] : SSet.{u})) ≫ H.h
  h₀ := by
    change SSet.ι₀ ≫ _ = k ≫ f
    rw [SSet.ι₀_comp_assoc, H.h₀]
  h₁ := by
    change SSet.ι₁ ≫ _ = k ≫ g
    rw [SSet.ι₁_comp_assoc, H.h₁]
  rel := ((SSet.Subcomplex.isInitialBot (X := L)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

theorem homEdge_homotopyPrecomp {L : SSet.{u}} (k : L ⟶ K) {f g : K ⟶ Y} (H : SSet.Homotopy f g)
    (x : L _⦋0⦌) : homEdge (homotopyPrecomp k H) x = homEdge H (k.app (op ⦋0⦌) x) := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [homEdge_yoneda, homEdge_yoneda]
  exact vertexEvaluation_whiskerRight x k H.h

/-- Composition of a natural transformation with a functor. -/
@[expose] def homotopyPostcomp {Z : SSet.{u}} (k : Y ⟶ Z) {f g : K ⟶ Y} (H : SSet.Homotopy f g) :
    SSet.Homotopy (f ≫ k) (g ≫ k) where
  h := H.h ≫ k
  h₀ := by
    change SSet.ι₀ ≫ _ = f ≫ k
    rw [← Category.assoc, H.h₀]
  h₁ := by
    change SSet.ι₁ ≫ _ = g ≫ k
    rw [← Category.assoc, H.h₁]
  rel := ((SSet.Subcomplex.isInitialBot (X := K)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

theorem homEdge_homotopyPostcomp {Z : SSet.{u}} (k : Y ⟶ Z) {f g : K ⟶ Y}
    (H : SSet.Homotopy f g) (x : K _⦋0⦌) :
    homEdge (homotopyPostcomp k H) x = (homEdge H x).map k := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  refine (homEdge_yoneda _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _))
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ k) (homEdge_yoneda H x).symm)

/-- Naturality of a transformation in the homotopy category. -/
theorem homEdge_naturality {f g : K ⟶ Y} (H : SSet.Homotopy f g) {x y : K _⦋0⦌} (e : Edge x y) :
    homMk (e.map f) ≫ homMk (homEdge H y) = homMk (homEdge H x) ≫ homMk (e.map g) := by
  let k : (Δ[1] : SSet.{u}) ⟶ K := SSet.yonedaEquiv.symm e.edge
  have h₀ : k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
    have h := e.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
  have h₁ : k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
    have h := e.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
  have hend (i : Fin 2) : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
      (k ▷ (Δ[1] : SSet.{u})) ≫ H.h =
        lift (SSet.const (k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) (𝟙 _) ≫ H.h :=
    vertexEvaluation_whiskerRight _ k H.h
  have hside (i : Fin 2) : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      (k ▷ (Δ[1] : SSet.{u})) =
        k ≫ lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.comp_const]
  refine homMk_comp_eq_of_square (s := (k ▷ (Δ[1] : SSet.{u})) ≫ H.h) ?_ ?_ ?_ ?_
  · rw [← Category.assoc, hside, Category.assoc]
    refine (SSet.yonedaEquiv_symm_comp _ _).symm.trans (congrArg (k ≫ ·) ?_)
    exact H.h₀.symm
  · rw [hend, h₀]
    exact homEdge_yoneda _ _
  · rw [hend, h₁]
    exact homEdge_yoneda _ _
  · rw [← Category.assoc, hside, Category.assoc]
    refine (SSet.yonedaEquiv_symm_comp _ _).symm.trans (congrArg (k ≫ ·) ?_)
    exact H.h₁.symm

end Homotopies

/-! ### The counit of an adjunction -/

section Counit

variable {A X : SSet.{u}} [A.Quasicategory] [X.Quasicategory] {l : A ⟶ X} {r : X ⟶ A}

omit [A.Quasicategory] in
private theorem homMk_opEdge_comp_iff {a b c : A _⦋0⦌} [A.Quasicategory] {f : Edge a b}
    {g : Edge b c} {h : Edge a c} :
    homMk (opEdge g) ≫ homMk (opEdge f) = homMk (opEdge h) ↔ homMk f ≫ homMk g = homMk h := by
  have : A.op.Quasicategory := quasicategory_op
  constructor
  · intro w
    obtain ⟨t⟩ := compStruct_of_homMk_comp_eq w
    exact HomotopyCategory.homMk_comp_homMk (unopTriangle t)
  · intro w
    obtain ⟨t⟩ := compStruct_of_homMk_comp_eq w
    exact HomotopyCategory.homMk_comp_homMk (opTriangle t)

omit [A.Quasicategory] [X.Quasicategory] in
private theorem opEdge_homEdge_opCounit
    (θ : AdjunctionUnitTransformation (opFunctor.map r) (opFunctor.map l)) (x : X _⦋0⦌) :
    (opEdge (homEdge θ.opCounit x)).edge = (θ.component (opObjEquiv.symm x)).edge := by
  have hComponent := congrArg SSet.yonedaEquiv (θ.component_yoneda (opObjEquiv.symm x))
  rw [Equiv.apply_symm_apply] at hComponent
  have hε := congrArg SSet.yonedaEquiv (homEdge_yoneda θ.opCounit x)
  rw [Equiv.apply_symm_apply] at hε
  rw [hComponent, opEdge_edge, hε]
  let s : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let c := (SSet.const (opObjEquiv.symm x) : (Δ[1] : SSet.{u}) ⟶ X.op).app (op ⦋1⦌) s
  change opObjEquiv.symm (opObjEquiv (θ.h.app (op ⦋1⦌)
      (c, opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌) s)))) =
    θ.h.app (op ⦋1⦌) (c, s)
  rw [Equiv.symm_apply_apply]
  apply congrArg (fun t : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ θ.h.app (op ⦋1⦌) (c, t))
  apply stdSimplex.ext
  intro j
  rw [stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
  exact Fin.rev_rev j

omit [A.Quasicategory] in
/-- An edge of the opposite simplicial set is the reversal of an edge. -/
private theorem exists_opEdge_eq {a b : A _⦋0⦌}
    (G : Edge (X := A.op) (opObjEquiv.symm b) (opObjEquiv.symm a)) :
    ∃ g : Edge a b, opEdge g = G :=
  ⟨Edge.mk (opObjEquiv G.edge) (by simp [δ_opObjEquiv, G.tgt_eq])
    (by simp [δ_opObjEquiv, G.src_eq]), Edge.ext (Equiv.symm_apply_apply _ _)⟩

/-- The counit obtained from a unit of the opposite adjunction is universal in the homotopy
category. -/
private theorem bijective_opCounit [A.op.Quasicategory] [X.op.Quasicategory]
    (θ : AdjunctionUnitTransformation (opFunctor.map r) (opFunctor.map l)) (hθ : θ.IsUnit)
    (a : A _⦋0⦌) (x : X _⦋0⦌) :
    Function.Bijective fun g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) x) ↦
      ((mapHomotopyCategory l).map g ≫ homMk (homEdge θ.opCounit x) :
        HomotopyCategory.mk (l.app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk x) := by
  let adj := ordinaryAdjunction θ hθ
  have hcomp : θ.component (opObjEquiv.symm x) = opEdge (homEdge θ.opCounit x) :=
    Edge.ext (opEdge_homEdge_opCounit θ x).symm
  -- Composition with the unit of the opposite adjunction.
  have hadj (G : Edge (X := A.op) (opObjEquiv.symm (r.app (op ⦋0⦌) x)) (opObjEquiv.symm a)) :
      adj.homEquiv (HomotopyCategory.mk (opObjEquiv.symm x))
        (HomotopyCategory.mk (opObjEquiv.symm a)) (homMk G) =
      homMk (opEdge (homEdge θ.opCounit x)) ≫ homMk (G.map (opFunctor.map l)) := by
    refine Eq.trans (Adjunction.homEquiv_unit ..) (congrArg (· ≫ _) ?_)
    exact (ordinaryAdjunction_unit_app θ hθ (opObjEquiv.symm x)).trans (congrArg homMk hcomp)
  have hiff (g : Edge a (r.app (op ⦋0⦌) x)) (f : Edge (l.app (op ⦋0⦌) a) x) :
      adj.homEquiv (HomotopyCategory.mk (opObjEquiv.symm x))
        (HomotopyCategory.mk (opObjEquiv.symm a)) (homMk (opEdge g)) = homMk (opEdge f) ↔
      homMk (g.map l) ≫ homMk (homEdge θ.opCounit x) = homMk f := by
    have h := homMk_opEdge_comp_iff (f := g.map l) (g := homEdge θ.opCounit x) (h := f)
    exact ⟨fun h' ↦ h.1 ((hadj _).symm.trans h'), fun h' ↦ (hadj _).trans (h.2 h')⟩
  constructor
  · intro g₁ g₂ h
    obtain ⟨g₁, rfl⟩ := exists_homMk_eq g₁
    obtain ⟨g₂, rfl⟩ := exists_homMk_eq g₂
    obtain ⟨f, hf⟩ := exists_homMk_eq (homMk (g₂.map l) ≫ homMk (homEdge θ.opCounit x))
    have h₁ := (hiff g₁ f).2 (h.trans hf.symm)
    have h₂ := (hiff g₂ f).2 hf.symm
    have h₃ := adj.homEquiv _ _ |>.injective (h₁.trans h₂.symm)
    have h₄ := (homMk_opEdge_comp_iff (f := g₁) (g := Edge.id _) (h := g₂)).1 (by
      rw [opEdge_id, HomotopyCategory.homMk_id, Category.id_comp]
      exact h₃)
    rwa [HomotopyCategory.homMk_id, Category.comp_id] at h₄
  · intro f
    obtain ⟨f, rfl⟩ := exists_homMk_eq f
    obtain ⟨G, hG⟩ := (adj.homEquiv (HomotopyCategory.mk (opObjEquiv.symm x))
      (HomotopyCategory.mk (opObjEquiv.symm a))).surjective (homMk (opEdge f))
    obtain ⟨G, rfl⟩ : ∃ G' : Edge (X := A.op) (opObjEquiv.symm (r.app (op ⦋0⦌) x))
        (opObjEquiv.symm a), homMk G' = G := exists_homMk_eq G
    obtain ⟨g, rfl⟩ := exists_opEdge_eq G
    exact ⟨homMk g, (hiff g f).1 hG⟩

/-- **The counit of an adjunction.** A unit transformation `η` for `l` and `r` has a counit
transformation `ε`. The triangle identity `l ⟶ l r l ⟶ l` holds in the homotopy category, and the
components of `ε` are universal there. -/
theorem exists_counit (η : AdjunctionUnitTransformation l r) (hη : η.IsUnit) :
    ∃ ε : SSet.Homotopy (r ≫ l) (𝟙 X),
      (∀ a : A _⦋0⦌, (homMk ((homEdge η a).map l) ≫ homMk (homEdge ε (l.app (op ⦋0⦌) a)) :
        HomotopyCategory.mk (l.app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk (l.app (op ⦋0⦌) a)) = 𝟙 _) ∧
      ∀ (a : A _⦋0⦌) (x : X _⦋0⦌), Function.Bijective
        fun g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) x) ↦
          ((mapHomotopyCategory l).map g ≫ homMk (homEdge ε x) :
            HomotopyCategory.mk (l.app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk x) := by
  have : A.op.Quasicategory := quasicategory_op
  have : X.op.Quasicategory := quasicategory_op
  have hlr : IsQuasicategoryLeftAdjoint l r :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation l r).2 ⟨η, hη⟩
  obtain ⟨θ, hθ⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hlr.op
  let ε₀ := θ.opCounit
  let adj := ordinaryAdjunction η hη
  let L := mapHomotopyCategory l
  let R := mapHomotopyCategory r
  have hunit (a : A _⦋0⦌) : adj.unit.app (HomotopyCategory.mk a) = homMk (homEdge η a) :=
    ordinaryAdjunction_unit_app η hη a
  -- The composite `r ⟶ r l r ⟶ r` of `η` and `ε₀`.
  let H₁ : SSet.Homotopy r (r ≫ l ≫ r) := homotopyPrecomp r η
  let H₂ : SSet.Homotopy (r ≫ l ≫ r) r := homotopyPostcomp r ε₀
  obtain ⟨b, hb⟩ := exists_homotopy_comp H₁ H₂
  have hb' (x : X _⦋0⦌) : homMk (homEdge b x) =
      adj.unit.app (HomotopyCategory.mk (r.app (op ⦋0⦌) x)) ≫ R.map (homMk (homEdge ε₀ x)) := by
    rw [← hb, hunit]
    exact congrArg₂ (· ≫ ·) (congrArg homMk (homEdge_homotopyPrecomp r η x))
      (congrArg homMk (homEdge_homotopyPostcomp r ε₀ x))
  have hbij (a : A _⦋0⦌) (x : X _⦋0⦌) : Function.Bijective
      fun g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) x) ↦
        g ≫ homMk (homEdge b x) := by
    have h := (adj.homEquiv (HomotopyCategory.mk a) (HomotopyCategory.mk x)).bijective.comp
      (bijective_opCounit θ hθ a x)
    refine Eq.mpr (congrArg Function.Bijective (funext fun g ↦ ?_)) h
    refine (congrArg (g ≫ ·) (hb' x)).trans (Eq.trans ?_ (Adjunction.homEquiv_unit adj _ _
      (L.map g ≫ homMk (homEdge ε₀ x))).symm)
    refine Eq.trans ?_ (congrArg (adj.unit.app (HomotopyCategory.mk a) ≫ ·)
      (R.map_comp (L.map g) (homMk (homEdge ε₀ x))).symm)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (adj.unit.naturality g)).trans (Category.assoc _ _ _))
  have hiso (x : X _⦋0⦌) : IsIso (homMk (homEdge b x)) := by
    obtain ⟨s, hs⟩ := (hbij (r.app (op ⦋0⦌) x) x).2 (𝟙 _)
    refine ⟨s, (hbij (r.app (op ⦋0⦌) x) x).1 ?_, hs⟩
    change (_ ≫ s) ≫ _ = 𝟙 _ ≫ _
    rw [Category.assoc, show s ≫ _ = _ from hs, Category.comp_id, Category.id_comp]
  obtain ⟨b', hbb'⟩ := exists_homotopy_inverse b hiso
  let H₃ : SSet.Homotopy (r ≫ l) (r ≫ l) := homotopyPostcomp l b'
  obtain ⟨ε, hε⟩ := exists_homotopy_comp H₃ ε₀
  have hε' (x : X _⦋0⦌) : homMk (homEdge ε x) =
      L.map (homMk (homEdge b' x)) ≫ homMk (homEdge ε₀ x) := by
    rw [← hε]
    exact congrArg (· ≫ _) (congrArg homMk (homEdge_homotopyPostcomp l b' x))
  -- The components of `ε` are the counit of the adjunction of homotopy categories.
  have hcounit (x : X _⦋0⦌) : homMk (homEdge ε x) = adj.counit.app (HomotopyCategory.mk x) := by
    apply (adj.homEquiv (HomotopyCategory.mk (r.app (op ⦋0⦌) x)) (HomotopyCategory.mk x)).injective
    refine Eq.trans ?_ (adj.right_triangle_components (HomotopyCategory.mk x)).symm
    refine (Adjunction.homEquiv_unit ..).trans ?_
    refine (congrArg (adj.unit.app _ ≫ ·) ((congrArg R.map (hε' x)).trans
      (R.map_comp _ _))).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ R.map (homMk (homEdge ε₀ x)))
      (adj.unit.naturality (homMk (homEdge b' x))).symm).trans ((Category.assoc _ _ _).trans ?_)
    have h : homMk (homEdge b' x) ≫ homMk (homEdge b x) = 𝟙 _ := by
      have := hiso x
      rw [← cancel_epi (homMk (homEdge b x)), ← Category.assoc, hbb', Category.id_comp,
        Category.comp_id]
    exact (congrArg (homMk (homEdge b' x) ≫ ·) (hb' x).symm).trans h
  refine ⟨ε, fun a ↦ ?_, fun a x ↦ ?_⟩
  · refine Eq.trans ?_ (adj.left_triangle_components (HomotopyCategory.mk a))
    exact congrArg₂ (· ≫ ·) (congrArg L.map (hunit a)).symm (hcounit _)
  · have h := (adj.homEquiv (HomotopyCategory.mk a) (HomotopyCategory.mk x)).symm.bijective
    refine Eq.mpr (congrArg Function.Bijective (funext fun g ↦ ?_)) h
    exact (congrArg (L.map g ≫ ·) (hcounit x)).trans
      (Adjunction.homEquiv_counit adj (HomotopyCategory.mk a) (HomotopyCategory.mk x) g).symm

end Counit

end SliceClassification

end

end HigherToposTheory
