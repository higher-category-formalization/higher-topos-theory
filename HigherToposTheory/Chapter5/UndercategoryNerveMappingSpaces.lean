module

public import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
public import HigherToposTheory.Chapter5.UndercategoryTriangles
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter5.CoherentNerveTriangles
import all HigherToposTheory.Chapter5.UndercategoryTriangles
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import HigherToposTheory.Chapter2.CartesianFiberSequences
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite

/-!
# Mapping spaces in an undercategory of the nerve of a simplicial category

Let `B` be an ∞-category isomorphic to the coherent nerve of a simplicial category `C`, and let
`p : x ⟶ y` and `φ : x ⟶ z` be arrows of `C`. Assume that `Hom(y, z)` and `Hom(x, z)` are Kan
complexes, and let `Hom(y, z) ⟶ E ⟶ Hom(x, z)` be a factorization of the composition with `p` into
an equivalence `k` and a Kan fibration `q`. Then the fibre of `q` over `φ` is equivalent to the
mapping space from `p` to `φ` in the undercategory of `B` at `x`
(`exists_equivalence_leftMappingSpace_undercategoryVertex`).

A map `t` from `p` to `φ` is a triangle. It consists of an arrow `ψ : y ⟶ z` and a homotopy from `φ`
to `ψ ∘ p` (`undercategoryHomotopy`). A point `P` of the fibre goes to the path component of `t` if
and only if `P` is joined with `k(ψ)` by an edge of `E` over this homotopy. So the description takes
place in the homotopy fibre of the composition with `p`, and it determines the equivalence on path
components.

The equivalence is the composite of named maps (`IsUndercategoryComparison`), and this determines it
up to homotopy (`IsUndercategoryComparison.unique`).

The equivalence is not shown to be natural in `z` or `φ`.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory.UndercategoryMappingFiber
open LeanFormalizations.Quasicategories
  hiding rightMappingSpace rightMappingSpaceMap rightMappingSpaceHomEquiv
    rightMappingSpace_kanComplex
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

variable {B : SmallSimplicialCategory.{u}} {C : SSet.{u}} (i : simplicialNerveFunctor.obj B ≅ C)
  {x y z : ForgetEnrichment SSet.{u} B}

private theorem quasicategory_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [X.Quasicategory] :
    Y.Quasicategory := by
  have : InnerFibration e.inv := (innerFibration_iff e.inv).2
    (MorphismProperty.of_isIso _ e.inv)
  exact SSet.quasicategory_of_innerFibration e.inv

/-- The edge of `C ≅ N(B)` given by an arrow of the simplicial category `B`. -/
abbrev nerveIsoEdge (p : x ⟶ y) : Edge (i.hom.app (op ⦋0⦌) (simplicialNerveVertex x))
    (i.hom.app (op ⦋0⦌) (simplicialNerveVertex y)) :=
  (simplicialNerveEdge p).map i.hom

/-- The edge of `N(B)` given by an arrow of `B`, as a coherent nerve edge. -/
@[expose] def arrowNerveEdge (p : x ⟶ y) : CoherentNerveEdge (C := B) x y :=
  ⟨SSet.yonedaEquiv.symm (simplicialNerveEdge p).edge,
    ⟨(coherentNerveEdge_source _).trans (congrArg (fun s ↦ EnrichedFunctor.obj s
      coherentIntervalSource) 
        (Equiv.apply_symm_apply SSet.yonedaEquiv (simplicialNerveEdge p).edge)),
    (coherentNerveEdge_target _).trans (congrArg (fun s ↦ EnrichedFunctor.obj s
      coherentIntervalTarget)
        (Equiv.apply_symm_apply SSet.yonedaEquiv (simplicialNerveEdge p).edge))⟩⟩

private theorem coherentNerveEdgeEquiv_vertex {x y : B}
    (f : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj B) (h : _ ∧ _)
    (s : (simplicialNerveFunctor.obj B) _⦋1⦌) (hs : SSet.yonedaEquiv f = s)
    (hx : EnrichedFunctor.obj s coherentIntervalSource = x)
    (hy : EnrichedFunctor.obj s coherentIntervalTarget = y) :
    coherentNerveEdgeEquiv x y ⟨f, h⟩ = SSet.unitHomEquiv _ (eHomEquiv SSet.{u}
      (thickenedIntervalPath.{u}) ≫ RightMappingComparison.homMap s hx hy) := by
  subst hs hx hy
  rw [coherentNerveEdgeEquiv_apply]
  have hs : Subsingleton
      (𝟙_ SSet.{u} ⟶ (coherentIntervalSource.{u} ⟶[SSet.{u}] coherentIntervalTarget)) :=
    ⟨fun a b ↦ (cancel_mono coherentIntervalPathIso.inv).1
      (CartesianMonoidalCategory.toUnit_unique _ _)⟩
  exact congrArg (fun g ↦ SSet.unitHomEquiv _ (g ≫ _)) (hs.elim _ _)

private theorem coherentNerveEdgeEquiv_arrowNerveEdge (p : x ⟶ y) :
    coherentNerveEdgeEquiv (C := B) x y (arrowNerveEdge p) =
      SSet.unitHomEquiv _ (eHomEquiv SSet.{u} p) := by
  refine (coherentNerveEdgeEquiv_vertex (x := x) (y := y) _ _ (simplicialNerveEdge p).edge
    (Equiv.apply_symm_apply _ _) rfl rfl).trans ?_
  refine congrArg (SSet.unitHomEquiv _) ((congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_)
  refine (eHomEquiv_thickeningFunctorHom (C := ForgetEnrichment SSet.{u} B) _ _).symm.trans ?_
  exact congrArg (eHomEquiv SSet.{u}) (simplicialNerveEdgeHom_ordinaryToSimplicialNerve p)

/-- The isomorphism of `C.op` with the coherent nerve of the opposite of `B`, for `C ≅ N(B)`. -/
abbrev nerveIsoOp : C.op ≅ simplicialNerveFunctor.obj (NativeCoherentOpposite.O B) :=
  opFunctor.mapIso i.symm ≪≫ coherentNerveOpIso B

theorem opEdgeMap_nerveIsoEdge (p : x ⟶ y) :
    opEdgeMap (SSet.yonedaEquiv.symm (nerveIsoEdge i p).edge) ≫ (nerveIsoOp i).hom =
      (arrowNerveEdge p).op.val := by
  have h : SSet.yonedaEquiv.symm (nerveIsoEdge i p).edge =
      SSet.yonedaEquiv.symm (simplicialNerveEdge p).edge ≫ i.hom :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  refine (congrArg (fun m ↦ opEdgeMap m ≫ (nerveIsoOp i).hom) h).trans ?_
  refine (congrArg (· ≫ (nerveIsoOp i).hom) (opEdgeMap_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg
    (opEdgeMap (SSet.yonedaEquiv.symm (simplicialNerveEdge p).edge) ≫ ·) ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
  exact (opFunctor.map_comp _ _).symm.trans
    ((congrArg opFunctor.map i.hom_inv_id).trans (opFunctor.map_id _))

/-- The simplicial functor of the triangle given by a point of a mapping space of `C_{x/}`, for
`C ≅ N(B)`. -/
def undercategoryTriangle {p : (Δ[0] : SSet.{u}) ⟶ C} {v w : (simplicialUndercategory p) _⦋0⦌}
    (t : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace v w) : cosimplicialThickening.obj ⦋2⦌ ⟶ B :=
  SSet.yonedaEquiv (leftMappingSpaceTriangle t ≫ i.inv)

private theorem yonedaEquiv_opposite_iso {p : (Δ[0] : SSet.{u}) ⟶ C}
    {v w : (simplicialUndercategory p) _⦋0⦌} (t : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace v w) :
    SSet.yonedaEquiv ((stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map (leftMappingSpaceTriangle t) ≫
      (nerveIsoOp i).hom) = (NativeCoherentOpposite.revForward ⦋2⦌).comp SSet.{u}
        (enrichedOppositeFunctor (undercategoryTriangle i t)) := by
  refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (yonedaEquiv_opposite _)
  have h : simplexOf (undercategoryTriangle i t) = leftMappingSpaceTriangle t ≫ i.inv :=
    SSet.yonedaEquiv.symm_apply_apply _
  rw [h, Functor.map_comp]
  simp only [Category.assoc]
  rfl

theorem coherentNerveEdgeOfPoint_eHomEquiv (p : x ⟶ y) :
    coherentNerveEdgeOfPoint (C := NativeCoherentOpposite.O B) (b := .op y) (c := .op x)
      (eHomEquiv SSet.{u} p) = (arrowNerveEdge p).op := by
  refine (coherentNerveEdgeOfPoint_eq _).trans ((Equiv.symm_apply_eq _).2 ?_)
  exact ((coherentNerveEdgeEquiv_op _).trans (coherentNerveEdgeEquiv_arrowNerveEdge p)).symm

theorem const_eHomEquiv (p : x ⟶ y) :
    (SSet.const ((eHomEquiv SSet.{u} p).app (op ⦋0⦌) PUnit.unit) :
      (Δ[0] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y)) =
      SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv (C := NativeCoherentOpposite.O B)
        (.op y) (.op x) (arrowNerveEdge p).op) := by
  refine (SSet.yonedaEquiv_symm_zero _).symm.trans (congrArg SSet.yonedaEquiv.symm ?_)
  exact ((coherentNerveEdgeEquiv_op _).trans (coherentNerveEdgeEquiv_arrowNerveEdge p)).symm

private theorem unit_whisker_braiding {A E C : SSet.{u}} (g : 𝟙_ SSet.{u} ⟶ E) (c : E ⊗ A ⟶ C) :
    (ρ_ A).inv ≫ A ◁ g ≫ (β_ A E).hom ≫ c = (λ_ A).inv ≫ g ▷ A ≫ c := by
  have h : (ρ_ A).inv ≫ (β_ A (𝟙_ SSet.{u})).hom = (λ_ A).inv := by
    rw [Iso.inv_comp_eq, Iso.eq_comp_inv, braiding_leftUnitor]
  rw [BraidedCategory.braiding_naturality_right_assoc, reassoc_of% h]

private theorem postcompose_op (p : x ⟶ y) (z : ForgetEnrichment SSet.{u} B) :
    enrichedHomPostcompose (C := NativeCoherentOpposite.O B) (.op z)
      (b := .op y) (c := .op x) (eHomEquiv SSet.{u} p) = eHomWhiskerRight SSet.{u} p z := by
  exact (enrichedHomPostcompose_formula _ _).trans
    (unit_whisker_braiding (eHomEquiv SSet.{u} p) (eComp SSet.{u} x y z))

/-! ### The triangle and the homotopy of a point -/

private theorem yonedaEquiv_const_obj {w : B} {m : (Δ[0] : SSet.{u}) ⟶ simplicialNerveFunctor.obj B}
    (h : m = SSet.const (simplicialNerveVertex (C := ForgetEnrichment SSet.{u} B) w)) :
    EnrichedFunctor.obj (SSet.yonedaEquiv m) ⟨⟨0⟩⟩ = w := by
  subst h
  exact congrArg (fun F : cosimplicialThickening.obj ⦋0⦌ ⟶ B ↦ F.obj ⟨⟨0⟩⟩)
    (SSet.yonedaEquiv_const (X := simplicialNerveFunctor.obj B)
      (simplicialNerveVertex (C := ForgetEnrichment SSet.{u} B) w))

private theorem const_nerveVertex_inv (w : ForgetEnrichment SSet.{u} B) :
    (SSet.const (i.hom.app (op ⦋0⦌) (simplicialNerveVertex w)) : (Δ[0] : SSet.{u}) ⟶ C) ≫ i.inv =
      SSet.const (simplicialNerveVertex w) := by
  rw [SSet.const_comp]
  exact congrArg SSet.const (ConcreteCategory.congr_hom (congr_app i.hom_inv_id (op ⦋0⦌)) _)

theorem undercategoryTriangle_zero
    {v w : (simplicialUndercategory (SSet.const (i.hom.app (op ⦋0⦌) (simplicialNerveVertex x)) :
      (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌} (t : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace v w) :
    (undercategoryTriangle i t).obj ⟨⟨0⟩⟩ = x := by
  refine Eq.trans ?_ (yonedaEquiv_const_obj (((congrArg (· ≫ i.inv)
    (map_inl_leftMappingSpaceTriangle t)).trans (const_nerveVertex_inv i x))))
  rw [Category.assoc, nerveYoneda_pre]
  rfl

theorem undercategoryTriangle_two {p : x ⟶ y} {φ : x ⟶ z} (t : (Δ[0] : SSet.{u}) ⟶
      leftMappingSpace (undercategoryVertex (nerveIsoEdge i p))
        (undercategoryVertex (nerveIsoEdge i φ))) :
    (undercategoryTriangle i t).obj ⟨⟨2⟩⟩ = z := by
  have h : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
      leftMappingSpaceTriangle t =
        SSet.const (i.hom.app (op ⦋0⦌) (simplicialNerveVertex z)) := by
    rw [map_inr_leftMappingSpaceTriangle, ← Category.assoc,
      stdSimplex_δ_zero_leftMappingSpaceEdge, SSet.const_comp,
      simplicialUndercategoryProjection_undercategoryVertex]
  refine Eq.trans ?_ (yonedaEquiv_const_obj (((congrArg (· ≫ i.inv) h).trans
    (const_nerveVertex_inv i z))))
  have h' : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
      leftMappingSpaceTriangle t) ≫ i.inv = stdSimplex.map (SimplexCategory.δ (0 : Fin 2) ≫
        AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫ leftMappingSpaceTriangle t ≫ i.inv := by
    rw [Functor.map_comp]
    simp only [Category.assoc]
    rfl
  rw [h', nerveYoneda_pre]
  rfl

/-- The homotopy of a point of a mapping space of an undercategory. Let `C ≅ N(B)`, and let `t` be a
map from `p : x ⟶ y` to `φ : x ⟶ z` in `C_{x/}` with underlying arrow `ψ : y ⟶ z`. The triangle of
`t` gives an edge of `Hom(x, z)` from `φ` to `ψ ∘ p`. -/
def undercategoryHomotopy {p : x ⟶ y} {φ : x ⟶ z} (t : (Δ[0] : SSet.{u}) ⟶
      leftMappingSpace (undercategoryVertex (nerveIsoEdge i p))
        (undercategoryVertex (nerveIsoEdge i φ))) : (Δ[1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] z) :=
  triangleHomotopy (undercategoryTriangle i t) (undercategoryTriangle_zero i t)
    (undercategoryTriangle_two i t)

/-- *The canonical comparison* of the fibre of `q` over `φ` with the mapping space from `p` to `φ`
in `C_{x/}`, where `k : Hom(y, z) ⟶ E` and `q : E ⟶ Hom(x, z)` factor the composition with `p`.
The opposite of `C` is the coherent nerve of the opposite `A` of `B` (`nerveIsoOp`), and the
composition with `p` in `B` is the postcomposition with `p` in `A`. The property means that `Θ` is
`IsArrowComparison` for `A`, `p`, `φ`, `k` and `q`; the factor `eqToHom` only rewrites the point `φ`
of `Hom(x, z)`. So `Θ` is homotopic to the composite of the following maps:

- the comparison of the fibre of `q` with the fibre of the space of triangles with last edge `p`,
  determined by `k` and the strict composition triangles (`IsFibreComparison`,
  `strictCompositionTriangle`),
- the isomorphism of this fibre with the opposite of the homotopy fibre of the precomposition
  (`precompositionFiberOpIso`),
- the natural isomorphism of a space with its opposite (`oppositeKanIso`),
- the isomorphism of the homotopy fibre with the mapping space (`precompositionFiberIso`).

These maps determine `Θ` up to homotopy (`IsUndercategoryComparison.unique`). -/
@[expose] def IsUndercategoryComparison (p : x ⟶ y) (φ : x ⟶ z) {E : SSet.{u}}
    (k : (y ⟶[SSet.{u}] z) ⟶ E) (q : E ⟶ (x ⟶[SSet.{u}] z))
    (Θ : pullback q (SSet.const ((eHomEquiv SSet.{u} φ).app (op ⦋0⦌) PUnit.unit) :
          (Δ[0] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] z)) ⟶
        leftMappingSpace (undercategoryVertex (nerveIsoEdge i p))
          (undercategoryVertex (nerveIsoEdge i φ))) : Prop :=
  ∃ Θ₀, @IsArrowComparison C (NativeCoherentOpposite.O B) (nerveIsoOp i) (.op z) (.op y) (.op x)
      _ _ _ ((opEdgeMap_nerveIsoEdge i p).trans
        (congrArg Subtype.val (coherentNerveEdgeOfPoint_eHomEquiv p)).symm)
      (arrowNerveEdge φ).op (opEdgeMap_nerveIsoEdge i φ) _
      (sourcePoint_arrowCone_edge (nerveIsoEdge i p))
      (sourcePoint_arrowCone_edge (nerveIsoEdge i φ)) E k q Θ₀ ∧
    Θ = eqToHom (congrArg (fun w ↦ pullback q w) (const_eHomEquiv φ)) ≫ Θ₀

/-- The canonical comparison is unique up to homotopy. -/
theorem IsUndercategoryComparison.unique [C.Quasicategory] {p : x ⟶ y} {φ : x ⟶ z}
    [hyz : (y ⟶[SSet.{u}] z).KanComplex] [hxz : (x ⟶[SSet.{u}] z).KanComplex]
    {E : SSet.{u}} {k : (y ⟶[SSet.{u}] z) ⟶ E} {q : E ⟶ (x ⟶[SSet.{u}] z)} [hq : Fibration q]
    (hk : categoricalEquivalences k)
    {Θ Θ' : pullback q (SSet.const ((eHomEquiv SSet.{u} φ).app (op ⦋0⦌) PUnit.unit) :
          (Δ[0] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] z)) ⟶
        leftMappingSpace (undercategoryVertex (nerveIsoEdge i p))
          (undercategoryVertex (nerveIsoEdge i φ))}
    (H : IsUndercategoryComparison i p φ k q Θ) (H' : IsUndercategoryComparison i p φ k q Θ') :
    toKanHomotopyCategory.map Θ = toKanHomotopyCategory.map Θ' := by
  have : C.op.Quasicategory := quasicategory_op
  have : (simplicialNerveFunctor.obj (NativeCoherentOpposite.O B)).Quasicategory :=
    quasicategory_of_iso (nerveIsoOp i)
  obtain ⟨Θ₀, h, e⟩ := H
  obtain ⟨Θ₁, h', e'⟩ := H'
  have h₀ := @IsArrowComparison.unique C (NativeCoherentOpposite.O B) (nerveIsoOp i) (.op z)
    (.op y) (.op x) _ _ _ _ _ _ _ hyz hxz _ _ _ E k q hq hk _ _ h h'
  exact (congrArg toKanHomotopyCategory.map e).trans ((Functor.map_comp _ _ _).trans
    ((congrArg (_ ≫ ·) h₀).trans ((Functor.map_comp _ _ _).symm.trans
      (congrArg toKanHomotopyCategory.map e').symm)))

private theorem exists_equivalence_leftMappingSpace_undercategoryVertex_aux [C.Quasicategory]
    (p : x ⟶ y)
    (φ : x ⟶ z) [hyz : (y ⟶[SSet.{u}] z).KanComplex] [hxz : (x ⟶[SSet.{u}] z).KanComplex]
    {E : SSet.{u}} {k : (y ⟶[SSet.{u}] z) ⟶ E} {q : E ⟶ (x ⟶[SSet.{u}] z)} [hq : Fibration q]
    {w : (Δ[0] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] z)} (hw : w = SSet.yonedaEquiv.symm
      (coherentNerveEdgeEquiv (C := NativeCoherentOpposite.O B) (.op z) (.op x)
        (arrowNerveEdge φ).op))
    (hk : categoricalEquivalences k) (hkq : k ≫ q = eHomWhiskerRight SSet.{u} p z) :
    ∃ Θ : pullback q w ⟶
        leftMappingSpace (undercategoryVertex (nerveIsoEdge i p))
          (undercategoryVertex (nerveIsoEdge i φ)),
      categoricalEquivalences Θ ∧ (∀ (P : (Δ[0] : SSet.{u}) ⟶ _) (ψ : y ⟶ z),
        leftMappingSpaceEdge (P ≫ Θ) ≫ simplicialUndercategoryProjection _ =
          SSet.yonedaEquiv.symm (nerveIsoEdge i ψ).edge →
        toKanHomotopyCategory.map (P ≫ pullback.fst _ _) = toKanHomotopyCategory.map
          ((SSet.const ((eHomEquiv SSet.{u} ψ).app (op ⦋0⦌) PUnit.unit) :
            (Δ[0] : SSet.{u}) ⟶ (y ⟶[SSet.{u}] z)) ≫ k)) ∧
      (∀ (P : (Δ[0] : SSet.{u}) ⟶ _) (t : (Δ[0] : SSet.{u}) ⟶ _) (ψ : y ⟶ z),
        leftMappingSpaceEdge t ≫ simplicialUndercategoryProjection _ =
          SSet.yonedaEquiv.symm (nerveIsoEdge i ψ).edge →
        (toKanHomotopyCategory.map (P ≫ Θ) = toKanHomotopyCategory.map t ↔
          PathOver q (undercategoryHomotopy i t) (P ≫ pullback.fst _ _)
            ((SSet.const ((eHomEquiv SSet.{u} ψ).app (op ⦋0⦌) PUnit.unit) :
              (Δ[0] : SSet.{u}) ⟶ (y ⟶[SSet.{u}] z)) ≫ k))) ∧
      ∃ Θ₀, @IsArrowComparison C (NativeCoherentOpposite.O B) (nerveIsoOp i) (.op z) (.op y) (.op x)
          _ _ _ ((opEdgeMap_nerveIsoEdge i p).trans
            (congrArg Subtype.val (coherentNerveEdgeOfPoint_eHomEquiv p)).symm)
          (arrowNerveEdge φ).op (opEdgeMap_nerveIsoEdge i φ) _
          (sourcePoint_arrowCone_edge (nerveIsoEdge i p))
          (sourcePoint_arrowCone_edge (nerveIsoEdge i φ)) E k q Θ₀ ∧
        Θ = eqToHom (congrArg (fun w ↦ pullback q w) hw) ≫ Θ₀ := by
  have : C.op.Quasicategory := quasicategory_op
  have : (simplicialNerveFunctor.obj (NativeCoherentOpposite.O B)).Quasicategory :=
    quasicategory_of_iso (nerveIsoOp i)
  have hf := (opEdgeMap_nerveIsoEdge i p).trans
    (congrArg Subtype.val (coherentNerveEdgeOfPoint_eHomEquiv p)).symm
  subst hw
  have hkq' : k ≫ q = enrichedHomPostcompose (C := NativeCoherentOpposite.O B) (.op z)
      (b := .op y) (c := .op x) (eHomEquiv SSet.{u} p) := hkq.trans (postcompose_op p z).symm
  obtain ⟨Θ, hΘ, H, H', H''⟩ := exists_equivalence_leftMappingSpace_of_source_eq
    (R := fun P v G h₀ h₂ ↦ PathOver q (triangleHomotopy G h₀ h₂) (P ≫ pullback.fst _ _)
      (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv (C := NativeCoherentOpposite.O B)
        (.op z) (.op y) v) ≫ k))
    (S := fun p₀ h₁ h₂ Θ ↦ @IsArrowComparison C (NativeCoherentOpposite.O B) (nerveIsoOp i) (.op z)
      (.op y) (.op x) _ _ _ hf (arrowNerveEdge φ).op (opEdgeMap_nerveIsoEdge i φ) p₀ h₁ h₂ E k q Θ)
    (nerveIsoOp i)
    (sourcePoint_arrowCone_edge (nerveIsoEdge i p)) (sourcePoint_arrowCone_edge (nerveIsoEdge i φ))
    (@exists_equivalence_leftMappingSpace_undercategory C (NativeCoherentOpposite.O B)
      (nerveIsoOp i) (.op z) (.op y) (.op x) _ _ _ hf
      (arrowNerveEdge φ).op (opEdgeMap_nerveIsoEdge i φ) _ _ hyz hxz _ E k q hq hk hkq')
  refine ⟨Θ, hΘ, fun P ψ hψ ↦ ?_, fun P t ψ hψ ↦ ?_,
    Θ, H'', (Category.id_comp _).symm⟩
  swap
  · have h := H' P t (arrowNerveEdge ψ).op _ (congrArg Opposite.op (undercategoryTriangle_two i t))
      (congrArg Opposite.op (undercategoryTriangle_zero i t))
      ((congrArg (fun m ↦ opEdgeMap m ≫ (nerveIsoOp i).hom) hψ).trans (opEdgeMap_nerveIsoEdge i ψ))
      (yonedaEquiv_opposite_iso i t)
    refine h.trans ?_
    have h₁ := triangleHomotopy_reverse (undercategoryTriangle i t)
      (undercategoryTriangle_zero i t) (undercategoryTriangle_two i t)
    exact iff_of_eq (congrArg₂ (fun m n ↦ PathOver q m _ (n ≫ k)) h₁ (const_eHomEquiv ψ).symm)
  refine (H P (arrowNerveEdge ψ).op ?_).trans ?_
  · exact (congrArg (fun m ↦ opEdgeMap m ≫ (nerveIsoOp i).hom) hψ).trans
      (opEdgeMap_nerveIsoEdge i ψ)
  · exact congrArg (fun m ↦ toKanHomotopyCategory.map (m ≫ k)) (const_eHomEquiv ψ).symm

/-- **Mapping spaces in an undercategory of a coherent nerve.** Let `B` be a simplicial category
with Kan Homs and `C ≅ N(B)`. Let `p : x ⟶ y` and `φ : x ⟶ z` be arrows of `B`. Let
`k : Hom(y, z) ⟶ E` be an equivalence and `q : E ⟶ Hom(x, z)` a Kan fibration such that `k ≫ q` is
the composition with `p`. The fibre of `q` over `φ` is equivalent to the mapping space from `p` to
`φ` in `C_{x/}`. If a point `P` of the fibre goes to a map whose underlying edge is given by
`ψ : y ⟶ z`, then `P` and `k(ψ)` lie in the same path component of `E`.

Let `t` be a map from `p` to `φ` with underlying edge `ψ`. The point `P` goes to the path component
of `t` if and only if `P` is joined with `k(ψ)` by an edge of `E` over the homotopy from `φ` to
`ψ ∘ p` given by `t` (`undercategoryHomotopy`).

The equivalence is the canonical comparison (`IsUndercategoryComparison`), so it is determined up to
homotopy. -/
theorem exists_equivalence_leftMappingSpace_undercategoryVertex [C.Quasicategory] (p : x ⟶ y)
    (φ : x ⟶ z) [hyz : (y ⟶[SSet.{u}] z).KanComplex] [hxz : (x ⟶[SSet.{u}] z).KanComplex]
    {E : SSet.{u}} {k : (y ⟶[SSet.{u}] z) ⟶ E} {q : E ⟶ (x ⟶[SSet.{u}] z)} [hq : Fibration q]
    (hk : categoricalEquivalences k) (hkq : k ≫ q = eHomWhiskerRight SSet.{u} p z) :
    ∃ Θ : pullback q (SSet.const ((eHomEquiv SSet.{u} φ).app (op ⦋0⦌) PUnit.unit) :
          (Δ[0] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] z)) ⟶
        leftMappingSpace (undercategoryVertex (nerveIsoEdge i p))
          (undercategoryVertex (nerveIsoEdge i φ)),
      categoricalEquivalences Θ ∧ (∀ (P : (Δ[0] : SSet.{u}) ⟶ _) (ψ : y ⟶ z),
        leftMappingSpaceEdge (P ≫ Θ) ≫ simplicialUndercategoryProjection _ =
          SSet.yonedaEquiv.symm (nerveIsoEdge i ψ).edge →
        toKanHomotopyCategory.map (P ≫ pullback.fst _ _) = toKanHomotopyCategory.map
          ((SSet.const ((eHomEquiv SSet.{u} ψ).app (op ⦋0⦌) PUnit.unit) :
            (Δ[0] : SSet.{u}) ⟶ (y ⟶[SSet.{u}] z)) ≫ k)) ∧
      (∀ (P : (Δ[0] : SSet.{u}) ⟶ _) (t : (Δ[0] : SSet.{u}) ⟶ _) (ψ : y ⟶ z),
        leftMappingSpaceEdge t ≫ simplicialUndercategoryProjection _ =
          SSet.yonedaEquiv.symm (nerveIsoEdge i ψ).edge →
        (toKanHomotopyCategory.map (P ≫ Θ) = toKanHomotopyCategory.map t ↔
          PathOver q (undercategoryHomotopy i t) (P ≫ pullback.fst _ _)
            ((SSet.const ((eHomEquiv SSet.{u} ψ).app (op ⦋0⦌) PUnit.unit) :
              (Δ[0] : SSet.{u}) ⟶ (y ⟶[SSet.{u}] z)) ≫ k))) ∧
      IsUndercategoryComparison i p φ k q Θ :=
  exists_equivalence_leftMappingSpace_undercategoryVertex_aux i p φ (const_eHomEquiv φ) hk hkq

/-- The homotopy of a map `t` from `p` to `φ` with underlying arrow `ψ` starts at `φ` and ends at
`ψ ∘ p`. -/
theorem undercategoryHomotopy_endpoints [C.Quasicategory] {p : x ⟶ y} {φ : x ⟶ z}
    [hyz : (y ⟶[SSet.{u}] z).KanComplex] [hxz : (x ⟶[SSet.{u}] z).KanComplex]
    (t : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace (undercategoryVertex (nerveIsoEdge i p))
      (undercategoryVertex (nerveIsoEdge i φ))) (ψ : y ⟶ z)
    (hψ : leftMappingSpaceEdge t ≫ simplicialUndercategoryProjection _ =
      SSet.yonedaEquiv.symm (nerveIsoEdge i ψ).edge) :
    stdSimplex.δ (1 : Fin 2) ≫ undercategoryHomotopy i t =
        SSet.const ((eHomEquiv SSet.{u} φ).app (op ⦋0⦌) PUnit.unit) ∧
      stdSimplex.δ (0 : Fin 2) ≫ undercategoryHomotopy i t =
        (SSet.const ((eHomEquiv SSet.{u} ψ).app (op ⦋0⦌) PUnit.unit) :
          (Δ[0] : SSet.{u}) ⟶ (y ⟶[SSet.{u}] z)) ≫ eHomWhiskerRight SSet.{u} p z := by
  obtain ⟨E, k, q, hq, hk, hkq⟩ := exists_replacement_by_kanFibration
    (eHomWhiskerRight SSet.{u} p z)
  obtain ⟨Θ, hΘ, -, H, -⟩ := exists_equivalence_leftMappingSpace_undercategoryVertex i p φ
    (hyz := hyz) (hxz := hxz) hk hkq
  let w : (Δ[0] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] z) :=
    SSet.const ((eHomEquiv SSet.{u} φ).app (op ⦋0⦌) PUnit.unit)
  have := kanFibration_pullback_snd q w
  have := kanComplex_point.{u}
  have : (pullback q w).KanComplex := isFibrant_of_fibration (pullback.snd q w)
  have := quasicategory_simplicialUndercategory
    (SSet.const (i.hom.app (op ⦋0⦌) (simplicialNerveVertex x)) : (Δ[0] : SSet.{u}) ⟶ C)
  have : (leftMappingSpace (undercategoryVertex (nerveIsoEdge i p))
      (undercategoryVertex (nerveIsoEdge i φ))).KanComplex := leftMappingSpace_kanComplex _ _
  obtain ⟨P, hP⟩ := exists_map_eq_of_categoricalEquivalences hΘ t
  obtain ⟨e, e₁, e₀, he⟩ := (H P t ψ hψ).1 hP
  constructor
  · rw [← he, ← Category.assoc, e₁, Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ w) (stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _)
  · rw [← he, ← Category.assoc, e₀, Category.assoc]
    exact congrArg (_ ≫ ·) hkq

end

end HigherToposTheory
