module

public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic
public import Mathlib.GroupTheory.Finiteness

import all HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter1.FundamentalGroupoidComparison
import HigherToposTheory.Chapter1.FundamentalGroupoidTower
import HigherToposTheory.Chapter5.SingularUnitFundamentalGroupoid
import Mathlib.Basic.Finite.Sigma

/-!
# Realized fundamental groupoid equivalence and finite generation of realized fundamental groups

Finitely many simplicial edges generate the group at a vertex. The comparison through the
singular-realization unit yields the canonical fundamental groupoid equivalence
`realizationFundamentalGroupoidFunctor` (sending each simplicial edge `e` to `⟦realizedEdgePath e⟧`),
its induced vertex-group isomorphism `realizedFundamentalGroupMulEquiv`, and transfers finite
generation to the geometric realization.
-/

public section

open CategoryTheory SSet Simplicial
open scoped Simplicial unitInterval

universe u

namespace HigherToposTheory

/-- For a fixed vertex, finitely many simplicial edges generate its group of
endomorphisms after choosing routes to their endpoints. -/
private theorem fg_simplicialEnd (K : SSet.{u}) [Finite (K _⦋1⦌)] (b : K _⦋0⦌) :
    Group.FG (End (SSet.FundamentalGroupoid.mk b)) := by
  classical
  have recovery : Function.LeftInverse (K.δ (n := 0) 0) (K.σ (n := 0) 0) := by
    intro x
    exact ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_σ_self' K (n := 0) (j := 0) (i := 0) (by decide)) x
  let : Finite (K _⦋0⦌) := Finite.of_injective (K.σ 0) recovery.injective
  let root := SSet.FundamentalGroupoid.mk b
  let route (x : K.FundamentalGroupoid) (hx : Nonempty (root ⟶ x)) : root ⟶ x :=
    if h : x = root then eqToHom h.symm else Classical.choice hx
  let based {x y : K.FundamentalGroupoid} (f : x ⟶ y)
      (hx : Nonempty (root ⟶ x)) (hy : Nonempty (root ⟶ y)) : End root :=
    End.of (route x hx ≫ f ≫ CategoryTheory.inv (route y hy))
  let edgeFinite (x y : K _⦋0⦌) : Finite (SSet.Edge x y) :=
    Finite.of_injective SSet.Edge.edge (fun _ _ h => SSet.Edge.ext h)
  let generator : (Σ (x : K _⦋0⦌) (y : K _⦋0⦌), SSet.Edge x y) → End root :=
    fun ⟨x, y, e⟩ =>
      if hx : Nonempty (root ⟶ SSet.FundamentalGroupoid.mk x) then
        based (SSet.FundamentalGroupoid.homMk e) hx
          (show Nonempty (root ⟶ SSet.FundamentalGroupoid.mk y) from
            ⟨route _ hx ≫ SSet.FundamentalGroupoid.homMk e⟩)
      else 1
  let H := Subgroup.closure (Set.range generator)
  have membership {x y : K.FundamentalGroupoid} (f : x ⟶ y) :
      ∀ (hx : Nonempty (root ⟶ x)) (hy : Nonempty (root ⟶ y)), based f hx hy ∈ H := by
    induction f using SSet.FundamentalGroupoid.hom_rec with
    | homMk e =>
      intro hx hy
      exact Subgroup.subset_closure ⟨⟨_, _, e⟩, dite_eq_left hx⟩
    | inv f ih =>
      intro hx hy
      have e : based (CategoryTheory.inv f) hx hy = (based f hy hx)⁻¹ := by
        apply End.homEquiv.injective
        change route _ hx ≫ CategoryTheory.inv f ≫ CategoryTheory.inv (route _ hy) =
          Groupoid.inv (route _ hy ≫ f ≫ CategoryTheory.inv (route _ hx))
        simp [IsIso.inv_comp, Category.assoc]
      rw [e]
      exact H.inv_mem (ih hy hx)
    | comp f g ihf ihg =>
      intro hx hz
      let hy : Nonempty (root ⟶ _) := ⟨route _ hx ≫ f⟩
      have e : based (f ≫ g) hx hz = based g hy hz * based f hx hy := by
        apply End.homEquiv.injective
        change route _ hx ≫ (f ≫ g) ≫ CategoryTheory.inv (route _ hz) =
          (route _ hx ≫ f ≫ CategoryTheory.inv (route _ hy)) ≫
            route _ hy ≫ g ≫ CategoryTheory.inv (route _ hz)
        simp [Category.assoc]
      rw [e]
      exact H.mul_mem (ihg hy hz) (ihf hx hy)
  refine Group.fg_iff.mpr ⟨Set.range generator, top_unique ?_, Set.finite_range generator⟩
  intro a _
  have rootRoute (h : Nonempty (root ⟶ root)) : route root h = 𝟙 root := by
    simp [route]
  change a ∈ H
  simpa only [based, rootRoute, IsIso.inv_id, Category.id_comp, Category.comp_id] using
    membership (x := root) (y := root) a.asHom ⟨𝟙 root⟩ ⟨𝟙 root⟩

/-- The continuous path in `|K|` realized by a simplicial edge `e : K.Edge a b`. -/
noncomputable def realizedEdgePath {K : SSet.{u}} {a b : K _⦋0⦌}
    (e : SSet.Edge a b) : Path (realizedVertex a) (realizedVertex b) :=
  FundamentalGroupoidTower.pathOfSingularEdge (toTop.obj K) (e.map (sSetTopAdj.unit.app K))

/-- Pointwise formula for `realizedEdgePath` via `TopCat.toSSetObjEquiv` and `sSetTopAdj.unit`. -/
theorem realizedEdgePath_apply {K : SSet.{u}} {a b : K _⦋0⦌} (e : SSet.Edge a b) (t : I) :
    realizedEdgePath e t =
      TopCat.toSSetObjEquiv (toTop.obj K) (Opposite.op ⦋1⦌)
        ((sSetTopAdj.unit.app K).app (Opposite.op ⦋1⦌) e.edge)
        (Convexity.StdSimplex.homeomorphI.symm t) := by
  rfl

/-- A composition 2-simplex induces the corresponding composition identity in
`FundamentalGroupoid |K|`. -/
theorem realizedEdgePath_comp {K : SSet.{u}} {x₀ x₁ x₂ : K _⦋0⦌}
    {e₀₁ : K.Edge x₀ x₁} {e₁₂ : K.Edge x₁ x₂} {e₀₂ : K.Edge x₀ x₂}
    (c : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    ((_root_.FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (realizedEdgePath e₀₁)) :
        _root_.FundamentalGroupoid.mk (realizedVertex x₀) ⟶
          _root_.FundamentalGroupoid.mk (realizedVertex x₁)) ≫
      (_root_.FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (realizedEdgePath e₁₂)) :
        _root_.FundamentalGroupoid.mk (realizedVertex x₁) ⟶
          _root_.FundamentalGroupoid.mk (realizedVertex x₂))) =
      _root_.FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (realizedEdgePath e₀₂)) := by
  rw [_root_.FundamentalGroupoid.comp_eq]
  exact Quotient.sound
    (FundamentalGroupoidTower.pathOfSingularEdge_comp (toTop.obj K)
      (c.map (sSetTopAdj.unit.app K)))

/-- Canonical equivalence functor `K.FundamentalGroupoid ⥤ FundamentalGroupoid |K|` for any
simplicial set `K`, sending `mk v` strictly to `FundamentalGroupoid.mk (realizedVertex v)` and
`homMk e` to `⟦realizedEdgePath e⟧`. -/
@[expose] noncomputable def realizationFundamentalGroupoidFunctor (K : SSet.{u}) :
    K.FundamentalGroupoid ⥤ _root_.FundamentalGroupoid (SSet.toTop.obj K) :=
  SSet.FundamentalGroupoid.desc
    (fun v ↦ _root_.FundamentalGroupoid.mk (realizedVertex v))
    (fun e ↦ _root_.FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (realizedEdgePath e)))
    (fun c ↦ realizedEdgePath_comp c)

@[simp]
theorem realizationFundamentalGroupoidFunctor_obj_mk (K : SSet.{u}) (v : K _⦋0⦌) :
    (realizationFundamentalGroupoidFunctor K).obj (SSet.FundamentalGroupoid.mk v) =
      _root_.FundamentalGroupoid.mk (realizedVertex v) := rfl

@[simp]
theorem realizationFundamentalGroupoidFunctor_map_homMk (K : SSet.{u}) {v w : K _⦋0⦌}
    (e : K.Edge v w) :
    (realizationFundamentalGroupoidFunctor K).map (SSet.FundamentalGroupoid.homMk e) =
      _root_.FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (realizedEdgePath e)) :=
  SSet.FundamentalGroupoid.desc_map_homMk _ _ _ e

variable (K : SSet.{u}) in

/-- The actual unit followed by the existing comparisons. -/
private noncomputable def comparison :
    K.FundamentalGroupoid ⥤ _root_.FundamentalGroupoid (SSet.toTop.obj K) :=
  haveI : (TopCat.toSSet.obj (SSet.toTop.obj K)).KanComplex :=
    FundamentalGroupoidTower.singularInfinityGroupoid_kanComplex (SSet.toTop.obj K)
  SSet.mapFundamentalGroupoid (sSetTopAdj.unit.app K) ⋙
    fromFundamentalGroupoid (TopCat.toSSet.obj (SSet.toTop.obj K)) ⋙
    FundamentalGroupoidTower.singularHomotopyCategoryToFundamentalGroupoid (SSet.toTop.obj K)

private theorem comparison_map_homMk {K : SSet.{u}} {a b : K _⦋0⦌} (e : SSet.Edge a b) :
    (comparison K).map (SSet.FundamentalGroupoid.homMk e) =
      (Path.Homotopic.Quotient.mk (realizedEdgePath e) :
        _root_.FundamentalGroupoid.mk (realizedVertex a) ⟶
          _root_.FundamentalGroupoid.mk (realizedVertex b)) := by
  let : (TopCat.toSSet.obj (toTop.obj K)).KanComplex :=
    FundamentalGroupoidTower.singularInfinityGroupoid_kanComplex (toTop.obj K)
  dsimp only [comparison, Functor.comp_map]
  rw [SSet.mapFundamentalGroupoid_map_homMk, fromFundamentalGroupoid_map_homMk]
  exact SSet.Truncated.HomotopyCategory.lift_map_homMk ..

private theorem realizationFundamentalGroupoidFunctor_eq_comparison (K : SSet.{u}) :
    realizationFundamentalGroupoidFunctor K = comparison K :=
  SSet.FundamentalGroupoid.functor_ext (fun _ ↦ rfl) (fun e ↦ by
    rw [realizationFundamentalGroupoidFunctor_map_homMk, comparison_map_homMk]
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])

/-- For every simplicial set `K`, `realizationFundamentalGroupoidFunctor K` is an equivalence
of groupoids. -/
instance isEquivalence_realizationFundamentalGroupoidFunctor (K : SSet.{u}) :
    (realizationFundamentalGroupoidFunctor K).IsEquivalence := by
  rw [realizationFundamentalGroupoidFunctor_eq_comparison]
  let := isEquivalence_mapFundamentalGroupoid_singularRealizationUnit K
  let : (TopCat.toSSet.obj (SSet.toTop.obj K)).KanComplex :=
    FundamentalGroupoidTower.singularInfinityGroupoid_kanComplex (SSet.toTop.obj K)
  have : (fromFundamentalGroupoid (TopCat.toSSet.obj (SSet.toTop.obj K))).IsEquivalence :=
    (Cat.equivOfIso
      (homotopyCategoryIsoFundamentalGroupoid
        (TopCat.toSSet.obj (SSet.toTop.obj K))).symm).isEquivalence_functor
  have : (FundamentalGroupoidTower.singularHomotopyCategoryToFundamentalGroupoid
      (SSet.toTop.obj K)).IsEquivalence :=
    (Cat.equivOfIso
      (FundamentalGroupoidTower.singularHomotopyCategoryIsoFundamentalGroupoid
        (SSet.toTop.obj K))).isEquivalence_functor
  unfold comparison
  infer_instance

variable (K : SSet.{u}) in
/-- Transfer of the based vertex group along the actual unit. -/
noncomputable def realizedFundamentalGroupMulEquiv (b : K _⦋0⦌) :
    End (SSet.FundamentalGroupoid.mk b) ≃*
      _root_.FundamentalGroup (SSet.toTop.obj K) (realizedVertex b) := by
  letI := isEquivalence_mapFundamentalGroupoid_singularRealizationUnit K
  letI : (TopCat.toSSet.obj (SSet.toTop.obj K)).KanComplex :=
    FundamentalGroupoidTower.singularInfinityGroupoid_kanComplex (SSet.toTop.obj K)
  let hF : (comparison K).FullyFaithful :=
    (Functor.FullyFaithful.ofFullyFaithful
      (SSet.mapFundamentalGroupoid (sSetTopAdj.unit.app K))).comp
        ((Cat.equivOfIso (homotopyCategoryIsoFundamentalGroupoid
          (TopCat.toSSet.obj (SSet.toTop.obj K))).symm).fullyFaithfulFunctor.comp
          ((Cat.equivOfIso (FundamentalGroupoidTower.singularHomotopyCategoryIsoFundamentalGroupoid
            (SSet.toTop.obj K))).fullyFaithfulFunctor))
  exact hF.mulEquivEnd (SSet.FundamentalGroupoid.mk b)

/-- `realizedFundamentalGroupMulEquiv K b` agrees with the endomorphism map of
`realizationFundamentalGroupoidFunctor K`. -/
theorem realizedFundamentalGroupMulEquiv_apply (K : SSet.{u}) (b : K _⦋0⦌)
    (p : End (SSet.FundamentalGroupoid.mk b)) :
    realizedFundamentalGroupMulEquiv K b p =
      (realizationFundamentalGroupoidFunctor K).mapEnd (SSet.FundamentalGroupoid.mk b) p := by
  apply End.ext
  have h := (Functor.congr_hom (realizationFundamentalGroupoidFunctor_eq_comparison K) p.asHom).symm
  change 𝟙 _ ≫ (comparison K).map p.asHom ≫ 𝟙 _ =
    (realizationFundamentalGroupoidFunctor K).map p.asHom at h
  rw [Category.id_comp, Category.comp_id] at h
  exact h

private theorem comparison_naturality {K X : SSet.{u}} (f : K ⟶ X) :
    comparison K ⋙ _root_.FundamentalGroupoid.map (toTop.map f).hom =
      SSet.mapFundamentalGroupoid f ⋙ comparison X := by
  refine SSet.FundamentalGroupoid.functor_ext
    (fun b ↦ congrArg _root_.FundamentalGroupoid.mk (realizedVertex_naturality f b)) ?_
  intro a b e
  dsimp only [Functor.comp_map]
  rw [SSet.mapFundamentalGroupoid_map_homMk, comparison_map_homMk, comparison_map_homMk]
  let ha := realizedVertex_naturality f a
  let hb := realizedVertex_naturality f b
  change Path.Homotopic.Quotient.mk ((realizedEdgePath e).map (toTop.map f).hom.continuous) =
    eqToHom (congrArg _root_.FundamentalGroupoid.mk ha) ≫
      _root_.FundamentalGroupoid.fromPath (.mk (realizedEdgePath (e.map f))) ≫
      eqToHom (congrArg _root_.FundamentalGroupoid.mk hb.symm)
  rw [_root_.FundamentalGroupoid.conj_eqToHom ha hb]
  change Path.Homotopic.Quotient.mk ((realizedEdgePath e).map (toTop.map f).hom.continuous) =
    .mk ((realizedEdgePath (e.map f)).cast (realizedVertex_naturality f a)
      (realizedVertex_naturality f b))
  congr 1
  ext t
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (sSetTopAdj.unit.naturality f)
    (Opposite.op ⦋1⦌)) e.edge
  change (f ≫ sSetTopAdj.unit.app X).app _ e.edge =
    (sSetTopAdj.unit.app K ≫ TopCat.toSSet.map (toTop.map f)).app _ e.edge at h
  change toTop.map f
      (TopCat.toSSetObjEquiv (toTop.obj K) _ ((sSetTopAdj.unit.app K).app _ e.edge)
        (Convexity.StdSimplex.homeomorphI.symm t)) =
    TopCat.toSSetObjEquiv (toTop.obj X) _ ((f ≫ sSetTopAdj.unit.app X).app _ e.edge)
      (Convexity.StdSimplex.homeomorphI.symm t)
  rw [h]
  rfl

/-- Naturality of `realizationFundamentalGroupoidFunctor` with respect to simplicial maps. -/
theorem realizationFundamentalGroupoidFunctor_naturality {K X : SSet.{u}} (f : K ⟶ X) :
    realizationFundamentalGroupoidFunctor K ⋙ _root_.FundamentalGroupoid.map (toTop.map f).hom =
      SSet.mapFundamentalGroupoid f ⋙ realizationFundamentalGroupoidFunctor X := by
  rw [realizationFundamentalGroupoidFunctor_eq_comparison,
    realizationFundamentalGroupoidFunctor_eq_comparison]
  exact comparison_naturality f

/-- The comparison intertwines the two actual based maps after identifying the target
basepoints by naturality of the realized vertex. -/
theorem realizedFundamentalGroupMulEquiv_naturality {K X : SSet.{u}} (f : K ⟶ X)
    (b : K _⦋0⦌) (p : End (SSet.FundamentalGroupoid.mk b)) :
    FundamentalGroup.mapOfEq (toTop.map f).hom (realizedVertex_naturality f b)
        (realizedFundamentalGroupMulEquiv K b p) =
      realizedFundamentalGroupMulEquiv X (f.app _ b)
        ((SSet.mapFundamentalGroupoid f).mapEnd (SSet.FundamentalGroupoid.mk b) p) := by
  apply End.ext
  let x := _root_.FundamentalGroupoid.mk (toTop.map f (realizedVertex b))
  let y := _root_.FundamentalGroupoid.mk (realizedVertex (f.app _ b))
  let e : x ≅ y := eqToIso (congrArg _root_.FundamentalGroupoid.mk (realizedVertex_naturality f b))
  let m : x ⟶ x := (comparison K ⋙ _root_.FundamentalGroupoid.map (toTop.map f).hom).map p.asHom
  let n : y ⟶ y := (SSet.mapFundamentalGroupoid f ⋙ comparison X).map p.asHom
  change (e.conj (End.of m)).asHom = n
  have h : m = e.hom ≫ n ≫ e.inv := Functor.congr_hom (comparison_naturality f) p.asHom
  rw [Iso.conj_apply_asHom]
  change e.inv ≫ m ≫ e.hom = n
  simp [h]

/-- The actual simplicial End-map at a vertex is bijective exactly when the actual
realized fundamental group map is bijective at that vertex. -/
theorem bijective_mapFundamentalGroupoid_mapEnd_iff_realized {K X : SSet.{u}} (f : K ⟶ X)
    (b : K _⦋0⦌) :
    Function.Bijective ((SSet.mapFundamentalGroupoid f).mapEnd (SSet.FundamentalGroupoid.mk b)) ↔
      Function.Bijective (FundamentalGroup.map (toTop.map f).hom (realizedVertex b)) := by
  let eK := realizedFundamentalGroupMulEquiv K b
  let eX := realizedFundamentalGroupMulEquiv X (f.app _ b)
  let e := (eqToIso (congrArg _root_.FundamentalGroupoid.mk (realizedVertex_naturality f b))).conj
  let g := (SSet.mapFundamentalGroupoid f).mapEnd (SSet.FundamentalGroupoid.mk b)
  let h := FundamentalGroup.map (toTop.map f).hom (realizedVertex b)
  have hn : e ∘ h ∘ eK = eX ∘ g := funext (realizedFundamentalGroupMulEquiv_naturality f b)
  calc
    Function.Bijective g ↔ Function.Bijective (eX ∘ g) := (eX.bijective.of_comp_iff' g).symm
    _ ↔ Function.Bijective (e ∘ h ∘ eK) := by rw [hn]
    _ ↔ Function.Bijective (h ∘ eK) := e.bijective.of_comp_iff' _
    _ ↔ Function.Bijective h := Function.Bijective.of_comp_iff _ eK.bijective

variable (K : SSet.{u}) in
private theorem surjective_realizedEndHom (b : K _⦋0⦌) :
    Function.Surjective (show End (SSet.FundamentalGroupoid.mk b) →*
      _root_.FundamentalGroup (SSet.toTop.obj K) (realizedVertex b) from
      (comparison K).mapEnd (SSet.FundamentalGroupoid.mk b)) :=
  (realizedFundamentalGroupMulEquiv K b).surjective

/-- The realized fundamental group of a finite simplicial set is finitely generated
at each vertex. -/
theorem fg_realizedFundamentalGroup (K : SSet.{u}) [K.Finite] (a : K _⦋0⦌) :
    Group.FG (FundamentalGroup (toTop.obj K) (realizedVertex a)) := by
  let := fg_simplicialEnd K a
  exact Group.fg_of_surjective (surjective_realizedEndHom K a)
end HigherToposTheory
