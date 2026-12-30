module

public import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import HigherToposTheory.Chapter5.DiagramsIntoTruncated
import HigherToposTheory.Chapter6.SlicePullbacks
import all LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import all LeanFormalizations.Quasicategories.CylinderMappingComponents
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import all HigherToposTheory.Chapter6.CechMonomorphism
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps

/-!
# Maps to discrete objects: colimits, effective epimorphisms and sphere cotensors

Let `T` be a `0`-truncated object of a quasicategory `C`. The mapping spaces `Map(-, T)` are
discrete, so several universal properties of `C` can be read in its homotopy category. We prove:

- `IsColimitDiagram.homMk_eq_of_isTruncatedObject`: two morphisms from a colimit to `T` are equal in
  the homotopy category as soon as their composites with the legs of the colimit cone are. The
  indexing simplicial set is arbitrary.
- `IsEffectiveEpimorphism.injective_homMk_comp`: if `f : x → y` is an effective epimorphism, then
  composition with `f` is injective on maps `y → T`. The quasicategory is arbitrary, since `y` is
  the colimit of a Čech nerve of `f` and all of its legs factor through `f`.
- `HasTrivialHomotopyGroup.exists_map_evaluation_comp_eq`: let `v` be an object of the slice
  `C_{/y}` whose homotopy group in degree `n` is trivial, for example a morphism `x → y` with this
  property. Let `ev : a → v` be the evaluation of the sphere cotensor of `v` in `C_{/y}`. Then every
  morphism of `C` from the source of `a` to `T` factors through `ev` in the homotopy category of
  `C`. Here `C` is assumed to have pullbacks and a final object.
- `HasTrivialHomotopyGroup.injective_constantSpheres_comp`: in the same situation, composition with
  the constant spheres `v → a` is injective on maps to `T`.

The constant spheres are given by a morphism `κ : Δ¹ ⋆ S ⟶ C` from the constant cone at `x` to a
cone `q` (`IsConstantConeMorphism`). This form is preserved by all functors. Such a `κ` exists if
`q` is a limit cone (`IsLimitDiagram.exists_isConstantConeMorphism`), and its edge between the cone
points is a section of every leg of `q` (`IsConstantConeMorphism.homMk_apexEdge_comp`).

The statements concern
[HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676) (April 9, 2017,
printed p. 658) and effective epimorphisms as in HTT §6.2.3. They are not numbered there.

For the first statement, let `q` be a colimit cone on `d : K ⟶ C`. A morphism from its cone point to
`T` extends to a cone on `K ⋆ Δ⁰` with cone point `T`. By the fibrewise criterion for colimits, the
component of this extension is determined by the component of its restriction to `K`. The components
of the space of cones under `d` with cone point `T` are the classes of morphisms from `d` to the
constant diagram at `T` in `Fun(K, C)` (HTT Corollary 4.2.1.7 and Lemma 4.2.4.3). Since `T` is
`0`-truncated, these are determined by their values at the vertices of `K`.

For the statements in the slice, the map to `T` is replaced by the map over `y` to `y × T`. It is a
`0`-truncated object of `C_{/y}`, so `HasTrivialHomotopyGroup.exists_sphereEvaluation_comp_eq`
applies there.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse cylinderMappingFiber
  cylinderMappingFiberHomEquiv cylinderMappingFiberVertexEquiv arrowEndpoint IsFinal
  exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Morphisms from a colimit -/

section Colimits

variable {K C : SSet.{u}}

/-- The edge of the cone `K ⋆ Δ⁰` from a vertex `k` of `K` to the cone point. -/
def rightConeEdge (k : K _⦋0⦌) : Edge ((simplicialJoinInl K (Δ[0] : SSet.{u})).app (op ⦋0⦌) k)
    (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}))) :=
  Edge.mk (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u}))))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, CechTruncation.δ_one_comp_joinEdge, SSet.const_comp,
      SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, CechTruncation.δ_zero_comp_joinEdge])

/-- The leg at `k` of a cone `q` on `K`, as an edge from the value of `q` at `k` to its cone
point. -/
def colimitConeLeg (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (k : K _⦋0⦌) :
    Edge ((colimitConeDiagram q).app (op ⦋0⦌) k) (colimitConeApex q) :=
  ((rightConeEdge k).map q).ofEq rfl (SSet.yonedaEquiv_comp _ _).symm

/-- The leg at `k` is the restriction of the cone to the join of `k` with the cone point. -/
theorem colimitConeLeg_edge (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (k : K _⦋0⦌) :
    (colimitConeLeg q k).edge = SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q) := by
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

/-- A point of the space of cones under `p` with cone point `T`, as a morphism from `p` to the
constant diagram at `T`. -/
private def coneFiberEdge (p : K ⟶ C) (T : C _⦋0⦌)
    (v : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategoryFiber p (SSet.const T)) :
    Edge (functionSpaceVertexEquiv K C p) (functionSpaceVertexEquiv K C (SSet.const T)) :=
  cylinderMappingFiberVertexEquiv _ _ (SSet.yonedaEquiv
    (v ≫ fatUndercategoryFiberComparison p (SSet.const T) ≫
      (fatUndercategoryFiberIsoMappingSpaceToConstant p T).hom))

/-- The edge represented by a point of a mapping space is the restriction of its cylinder. -/
private theorem cylinderMappingFiberVertexEquiv_edge {Q : SSet.{u}} (x y : Q _⦋0⦌)
    (f : (Δ[0] : SSet.{u}) ⟶ cylinderMappingFiber x y) :
    (cylinderMappingFiberVertexEquiv x y (SSet.yonedaEquiv f)).edge =
      SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const
        (stdSimplex.obj₀Equiv.symm 0)) ≫ (cylinderMappingFiberHomEquiv x y f).val) := by
  rw [LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv_uncurry, uncurry_eq]
  change ((ihom.ev (Δ[1] : SSet.{u})).app Q).app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), _) =
    ((ihom.ev (Δ[1] : SSet.{u})).app Q).app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), _)
  congr 2
  let g := f ≫ LeanFormalizations.Quasicategories.cylinderMappingFiberInclusion x y
  change ((ihom (Δ[1] : SSet.{u})).obj Q).map (SimplexCategory.σ (0 : Fin 1)).op
    (g.app _ (stdSimplex.objEquiv.symm (𝟙 _))) = g.app _ _
  rw [← NatTrans.naturality_apply]
  congr 1
  exact stdSimplex.ext _ _ fun i ↦ Subsingleton.elim (α := Fin 1) _ _

/-- A map from the interval to a simplex is determined by its endpoints. -/
private theorem hom_ext_of_endpoints {n : ℕ} {f g : (Δ[1] : SSet.{u}) ⟶ Δ[n]}
    (h : ∀ i : Fin 2, stdSimplex.δ i ≫ f = stdSimplex.δ i ≫ g) : f = g := by
  apply SSet.yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun i ↦ ?_
  have h' (j : Fin 2) := congrArg SSet.yonedaEquiv (h j)
  simp only [stdSimplex.yonedaEquiv_δ_comp] at h'
  fin_cases i
  · exact DFunLike.congr_fun (h' 1) 0
  · exact DFunLike.congr_fun (h' 0) 0

/-- Over a vertex `k`, the comparison from the cylinder to the join is the edge of the cone. -/
private theorem point_cylinderComparison (k : K _⦋0⦌) :
    CartesianMonoidalCategory.lift (SSet.const k)
      (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫
        (cylinderReorder K (Δ[0] : SSet.{u})).inv ≫ fatJoinCylinderComparison K (Δ[0] : SSet.{u}) =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  let l : (Δ[1] : SSet.{u}) ⟶ ((Δ[0] : SSet.{u}) ⊗ Δ[0]) ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift
      (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _)) (𝟙 _)
  have hl : CartesianMonoidalCategory.lift (SSet.const k)
      (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫ (cylinderReorder K (Δ[0] : SSet.{u})).inv =
      l ≫ (((SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ⊗ₘ 𝟙 (Δ[0] : SSet.{u})) ▷ Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [l, cylinderReorder, SSet.comp_const]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [l, cylinderReorder]
  have hc : l ≫ fatJoinCylinderComparison (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) =
      (simplicialJoinStdIso 0 0).inv := by
    rw [← Category.id_comp (simplicialJoinStdIso 0 0).inv, Iso.eq_comp_inv]
    refine hom_ext_of_endpoints fun i ↦ ?_
    let w : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[0] :=
      CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _)
    match i with
    | 0 =>
      have h : stdSimplex.δ (0 : Fin 2) ≫ l = w ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
            (stdSimplex.isTerminalObj₀.hom_ext _ _)
        · simp [l, stdSimplex.δ_zero_eq_const, SSet.comp_const]
      rw [← Category.assoc, ← Category.assoc, h, Category.assoc w, ι₁_fatJoinCylinderComparison,
        Category.comp_id, ← Iso.eq_comp_inv, CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv]
      simp [w]
    | 1 =>
      have h : stdSimplex.δ (1 : Fin 2) ≫ l = w ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
            (stdSimplex.isTerminalObj₀.hom_ext _ _)
        · simp [l, stdSimplex.δ_one_eq_const, SSet.comp_const]
      rw [← Category.assoc, ← Category.assoc, h, Category.assoc w, ι₀_fatJoinCylinderComparison,
        Category.comp_id, ← Iso.eq_comp_inv, CechTruncation.δ_one_comp_simplicialJoinStdIso_inv]
      simp [w]
  rw [← Category.assoc, hl, Category.assoc, fatJoinCylinderComparison_naturality, ← hc,
    Category.assoc]

/-- The value at `k` of the morphism given by a cone is the leg of the cone at `k`. -/
private theorem functionSpaceEdgeValue_coneFiberEdge (p : K ⟶ C) (T : C _⦋0⦌)
    (v : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategoryFiber p (SSet.const T)) (k : K _⦋0⦌) :
    (functionSpaceEdgeValue (coneFiberEdge p T v) k).edge =
      SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          thinConeProbe p T v) := by
  rw [functionSpaceEdgeValue_edge, coneFiberEdge, cylinderMappingFiberVertexEquiv_edge,
    ← SSet.yonedaEquiv_comp, comp_evalAtVertex, thinConeProbe_cylinderComparison,
    ← curry_natural_left, uncurry_curry]
  rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]
  simp only [← Category.assoc]
  rw [← point_cylinderComparison]
  simp only [Category.assoc]

/-- Two cones under `p` with cone point `T` lie in one component of the space of cones exactly when
they give the same morphism in the homotopy category of `Fun(K, C)`. -/
private theorem homMk_coneFiberEdge_eq_iff [C.Quasicategory] (p : K ⟶ C) (T : C _⦋0⦌)
    (v w : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategoryFiber p (SSet.const T)) :
    homMk (coneFiberEdge p T v) = homMk (coneFiberEdge p T w) ↔
      π₀.mk (SSet.yonedaEquiv v) = π₀.mk (SSet.yonedaEquiv w) := by
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : (fatUndercategoryFiber p (SSet.const T)).KanComplex := kanComplex_fatUndercategoryFiber p _
  let : (diagramMappingSpaceToConstant p T).KanComplex :=
    LeanFormalizations.Quasicategories.cylinderMappingFiber_kanComplex _ _
  let c := fatUndercategoryFiberComparison p (SSet.const T)
  let i := (fatUndercategoryFiberIsoMappingSpaceToConstant p T).hom
  have hc : Function.Bijective (mapπ₀ c) := bijective_mapπ₀_of_homotopyInverse
    (hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison p _)
  have hi : Function.Bijective (mapπ₀ i) := bijective_mapπ₀_of_homotopyInverse
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms i (MorphismProperty.of_isIso _ _))
  have h (v : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategoryFiber p (SSet.const T)) :
      LeanFormalizations.Quasicategories.cylinderMappingFiberComponentsEquiv _ _
        (mapπ₀ i (mapπ₀ c (π₀.mk (SSet.yonedaEquiv v)))) = homMk (coneFiberEdge p T v) :=
    LeanFormalizations.Quasicategories.cylinderMappingFiberComponentsEquiv_mk _
  rw [← h, ← h, EmbeddingLike.apply_eq_iff_eq, hi.1.eq_iff, hc.1.eq_iff]

/-- A cone under `p` with cone point `T` is a point of the space of such cones. -/
private theorem exists_thinConeProbe_eq (p : K ⟶ C) (T : C _⦋0⦌)
    (V : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (h₁ : simplicialJoinInl K Δ[0] ≫ V = p)
    (h₂ : simplicialJoinInr K Δ[0] ≫ V = SSet.const T) :
    ∃ v : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategoryFiber p (SSet.const T),
      thinConeProbe p T v = V := by
  refine ⟨pullback.lift ((simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨V, h₁⟩) (𝟙 _) ?_, ?_⟩
  · rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply, h₂, SSet.comp_const]
  · rw [thinConeProbe, pullback.lift_fst, Equiv.apply_symm_apply]

private theorem const_yonedaEquiv {X : SSet.{u}} (f : (Δ[0] : SSet.{u}) ⟶ X) :
    SSet.const (SSet.yonedaEquiv f) = f := by
  rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

private theorem const_app_vertex {X : SSet.{u}} (T : C _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const T : X ⟶ C).app (op ⦋0⦌) x = T := by
  change C.map _ T = T
  rw [← SimplexCategory.eq_const_to_zero (𝟙 ⦋0⦌)]
  exact ConcreteCategory.congr_hom (C.map_id _) T

/-- A constant map sends every edge to an identity, up to the equations of its endpoints. -/
private theorem homMk_map_const {X : SSet.{u}} (T : C _⦋0⦌) {x y : X _⦋0⦌} (e : Edge x y) :
    ∃ h, homMk (e.map (SSet.const T : X ⟶ C)) = eqToHom h := by
  have key {t t' : C _⦋0⦌} (e : Edge t t') (h : e.edge = C.σ 0 T) (ht : t = T) :
      ∃ h, homMk e = eqToHom h := by
    subst ht
    obtain rfl : t = t' := by
      rw [← e.tgt_eq, h]
      exact (Edge.id t).tgt_eq.symm
    exact ⟨rfl, by rw [show e = Edge.id t from Edge.ext h, HomotopyCategory.homMk_id, eqToHom_refl]⟩
  refine key _ ?_ (const_app_vertex T x)
  change C.map _ T = C.map _ T
  rw [← SimplexCategory.eq_const_to_zero]

/-- Equations between classes of edges depend only on the underlying `1`-simplices. -/
private theorem homMk_congr {x y x' y' : C _⦋0⦌} {e e' : Edge x y} {a a' : Edge x' y'}
    (h : e.edge = a.edge) (h' : e'.edge = a'.edge) (he : homMk e = homMk e') :
    homMk a = homMk a' := by
  obtain rfl : x = x' := by rw [← e.src_eq, h, a.src_eq]
  obtain rfl : y = y' := by rw [← e.tgt_eq, h, a.tgt_eq]
  rwa [← Edge.ext h, ← Edge.ext h']

private theorem homMk_comp_congr {x y z x' y' z' : C _⦋0⦌} {l : Edge x y} {e e' : Edge y z}
    {m : Edge x' y'} {a a' : Edge y' z'} (hl : l.edge = m.edge)
    (h : e.edge = a.edge) (h' : e'.edge = a'.edge)
    (he : homMk l ≫ homMk e = homMk l ≫ homMk e') :
    homMk m ≫ homMk a = homMk m ≫ homMk a' := by
  obtain rfl : x = x' := by rw [← l.src_eq, hl, m.src_eq]
  obtain rfl : y = y' := by rw [← l.tgt_eq, hl, m.tgt_eq]
  obtain rfl : z = z' := by rw [← e.tgt_eq, h, a.tgt_eq]
  rwa [← Edge.ext h, ← Edge.ext h', ← Edge.ext hl]

private theorem homMk_triangle_congr {x y z x' y' z' : C _⦋0⦌} {l : Edge x y} {e : Edge y z}
    {m : Edge x z} {l' : Edge x' y'} {e' : Edge y' z'} {m' : Edge x' z'} (hl : l.edge = l'.edge)
    (he : e.edge = e'.edge) (hm : m.edge = m'.edge) (h : homMk l ≫ homMk e = homMk m) :
    homMk l' ≫ homMk e' = homMk m' := by
  obtain rfl : x = x' := by rw [← l.src_eq, hl, l'.src_eq]
  obtain rfl : y = y' := by rw [← l.tgt_eq, hl, l'.tgt_eq]
  obtain rfl : z = z' := by rw [← e.tgt_eq, he, e'.tgt_eq]
  rwa [← Edge.ext hl, ← Edge.ext he, ← Edge.ext hm]

/-- The legs of a cone are compatible with the edges of its diagram. -/
theorem homMk_map_comp_homMk_colimitConeLeg (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    {k k' : K _⦋0⦌} (e : Edge k k') :
    homMk (e.map (colimitConeDiagram q)) ≫ homMk (colimitConeLeg q k') =
      homMk (colimitConeLeg q k) := by
  obtain ⟨v, hv⟩ := exists_thinConeProbe_eq (colimitConeDiagram q) (colimitConeApex q) q rfl
    (const_yonedaEquiv _).symm
  have hval (k : K _⦋0⦌) : homMk (functionSpaceEdgeValue (coneFiberEdge _ _ v) k) =
      homMk (colimitConeLeg q k) ≫ eqToHom (congrArg _ (const_app_vertex _ k).symm) := by
    refine (homMk_reindex (e' := colimitConeLeg q k) rfl (const_app_vertex _ k) ?_).trans
      (Category.id_comp _)
    rw [functionSpaceEdgeValue_coneFiberEdge, hv, colimitConeLeg_edge]
  have h := functionSpaceEdgeValue_naturality (coneFiberEdge _ _ v) e
  obtain ⟨h₁, h₂⟩ := homMk_map_const (colimitConeApex q) e
  rw [hval, hval, h₂, Category.assoc, eqToHom_trans, ← Category.assoc, cancel_mono] at h
  exact h

/-- **Morphisms from a colimit to a discrete object are determined by the legs.** Let `q` be a
colimit cone in a quasicategory and let `T` be a `0`-truncated object. Two morphisms from the cone
point to `T` whose composites with all legs of `q` agree in the homotopy category are equal
there. -/
theorem IsColimitDiagram.homMk_eq_of_isTruncatedObject [C.Quasicategory]
    {q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hq : IsColimitDiagram q) {T : C _⦋0⦌}
    (hT : IsTruncatedObject 0 T) {a b : Edge (colimitConeApex q) T}
    (h : ∀ k : K _⦋0⦌, homMk (colimitConeLeg q k) ≫ homMk a =
      homMk (colimitConeLeg q k) ≫ homMk b) : homMk a = homMk b := by
  let r := simplicialUndercategoryFiberRestrict q (simplicialJoinInl K Δ[0]) (SSet.const T)
  let x₁ := SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}))
  -- Extend a morphism from the cone point to the whole cone.
  have hext (a : Edge (colimitConeApex q) T) : ∃ v,
      (functionSpaceEdgeValue (coneFiberEdge q T v) x₁).edge = a.edge := by
    obtain ⟨v, hv⟩ := exists_thinConeProbe_eq (simplicialJoinInr K Δ[0] ≫ q) T
      ((simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm a.edge) (by
        rw [← CechTruncation.δ_one_comp_simplicialJoinStdIso_inv, Category.assoc,
          Iso.inv_hom_id_assoc, a.δ_one_yonedaEquiv_symm, Equiv.symm_apply_apply]) (by
        rw [← CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv, Category.assoc,
          Iso.inv_hom_id_assoc, a.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
    refine ⟨v ≫ colimitConeApexFiberSection q T, ?_⟩
    have hr := thinConeProbe_restrict q (simplicialJoinInr K Δ[0]) T
      (v ≫ colimitConeApexFiberSection q T)
    rw [Category.assoc, colimitConeApexFiberSection_restriction, Category.comp_id, hv] at hr
    rw [functionSpaceEdgeValue_coneFiberEdge, const_yonedaEquiv, ← hr, Iso.inv_hom_id_assoc,
      Equiv.apply_symm_apply]
  have hres (v) (k : K _⦋0⦌) : (functionSpaceEdgeValue (coneFiberEdge _ T (v ≫ r)) k).edge =
      (functionSpaceEdgeValue (coneFiberEdge q T v)
        ((simplicialJoinInl K (Δ[0] : SSet.{u})).app _ k)).edge := by
    rw [functionSpaceEdgeValue_coneFiberEdge, functionSpaceEdgeValue_coneFiberEdge,
      thinConeProbe_restrict, ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp,
      prod_comp, Category.comp_id, SSet.const_comp]
  obtain ⟨v, hv⟩ := hext a
  obtain ⟨w, hw⟩ := hext b
  have hK : homMk (coneFiberEdge _ T (v ≫ r)) = homMk (coneFiberEdge _ T (w ≫ r)) := by
    refine homMk_eq_of_functionSpaceEdgeValue (fun x ↦ ?_) fun k ↦ ?_
    · exact (const_app_vertex T x).symm ▸ hT
    · refine homMk_congr (hres v k).symm (hres w k).symm ?_
      have hn (v) := functionSpaceEdgeValue_naturality (coneFiberEdge q T v) (rightConeEdge k)
      obtain ⟨h₁, h₂⟩ := homMk_map_const T (rightConeEdge k)
      rw [h₂] at hn
      rw [← cancel_mono (eqToHom h₁), ← hn, ← hn]
      exact homMk_comp_congr rfl hv.symm hw.symm (h k)
  have hr : Function.Bijective (mapπ₀ r) :=
    bijective_mapπ₀_of_homotopyInverse ((isColimitDiagram_iff_coneFiberRestriction q).1 hq T)
  have hvw : π₀.mk (SSet.yonedaEquiv v) = π₀.mk (SSet.yonedaEquiv w) :=
    hr.1 ((homMk_coneFiberEdge_eq_iff _ T _ _).1 hK)
  exact homMk_congr hv hw (homMk_functionSpaceEdgeValue_eq
    ((homMk_coneFiberEdge_eq_iff _ T _ _).2 hvw) x₁)

end Colimits

/-! ### Effective epimorphisms -/

/-- **Effective epimorphisms are epimorphisms for discrete targets.** Let `f : x → y` be an
effective epimorphism of a quasicategory and let `T` be a `0`-truncated object. Two morphisms
`y → T` with the same composite with `f` are equal in the homotopy category. For `(-1)`-truncated
targets, where existence is the point, see
`IsEffectiveEpimorphism.nonempty_edge_of_isTruncatedObject`. -/
theorem IsEffectiveEpimorphism.injective_homMk_comp {C : SSet.{u}} [C.Quasicategory]
    {x y T : C _⦋0⦌} {f : Edge x y} (hf : IsEffectiveEpimorphism f) (hT : IsTruncatedObject 0 T) :
    Function.Injective fun χ : HomotopyCategory.mk y ⟶ HomotopyCategory.mk T ↦ homMk f ≫ χ := by
  intro χ χ' h
  dsimp only at h
  obtain ⟨V, hV, hres⟩ := hf
  obtain ⟨a, rfl⟩ := exists_edge_of_homotopyCategory_hom χ
  obtain ⟨b, rfl⟩ := exists_edge_of_homotopyCategory_hom χ'
  let q := augmentedSimplicialObjectConeEquiv C V
  let k₀ := CechTruncation.degreeVertex.{u} 0
  have hleg : (colimitConeLeg q k₀).edge = f.edge := by
    rw [colimitConeLeg_edge, ← hV.2, ← SSet.yonedaEquiv.symm.injective.eq_iff,
      Equiv.symm_apply_apply, ← augmentationEdgeMap_comp,
      ← CechTruncation.joinEdge_degreeVertex_zero_augmentation]
    simp only [q, k₀, augmentedSimplicialObjectConeEquiv_apply, Category.assoc]
  have hy : y = colimitConeApex q := by
    rw [← f.tgt_eq, ← hleg, (colimitConeLeg q k₀).tgt_eq]
  subst hy
  refine hres.homMk_eq_of_isTruncatedObject hT fun k ↦ ?_
  obtain ⟨e⟩ := CechTruncation.nonempty_edge_degreeVertex_zero k
  rw [← homMk_map_comp_homMk_colimitConeLeg q e, Category.assoc, Category.assoc]
  exact congrArg _ (homMk_comp_congr hleg.symm rfl rfl h)

/-! ### Morphisms from a constant cone -/

section ConstantCones

variable {C : SSet.{u}} {S : SSet.{u}}

/-- A map `κ : Δ¹ ⋆ S ⟶ C` is a morphism of cones from the constant cone at `x` to the cone `q`. If
`S` is a sphere and `q` exhibits the cotensor `x ^ S`, this is a coherent choice of the constant
spheres `x → x ^ S`. The condition is preserved by all functors, see
`IsConstantConeMorphism.comp`. -/
structure IsConstantConeMorphism (x : C _⦋0⦌) (q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C)
    (κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C) : Prop where
  /-- The first cone is constant. -/
  source : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 S) ≫ κ = SSet.const x
  /-- The second cone is `q`. -/
  target : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 S) ≫ κ = q

/-- Functors preserve morphisms from a constant cone. -/
theorem IsConstantConeMorphism.comp {D : SSet.{u}} {x : C _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C}
    (h : IsConstantConeMorphism x q κ) (F : C ⟶ D) :
    IsConstantConeMorphism (F.app (op ⦋0⦌) x) (q ≫ F) (κ ≫ F) :=
  ⟨by rw [← Category.assoc, h.source, SSet.const_comp], by rw [← Category.assoc, h.target]⟩

/-- The edge between the cone points of a morphism of cones. -/
def IsConstantConeMorphism.apexEdge {x : C _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C}
    (h : IsConstantConeMorphism x q κ) :
    Edge x (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q)) :=
  Edge.mk (SSet.yonedaEquiv (simplicialJoinInl (Δ[1] : SSet.{u}) S ≫ κ))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      ← simplicialJoinInl_naturality _ (𝟙 S), Category.assoc, h.source, SSet.comp_const,
      SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      ← simplicialJoinInl_naturality _ (𝟙 S), Category.assoc, h.target])

/-- The edge between the cone points is the restriction of the morphism of cones to `Δ¹`. -/
theorem IsConstantConeMorphism.yonedaEquiv_symm_apexEdge_edge {x : C _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C}
    (h : IsConstantConeMorphism x q κ) : SSet.yonedaEquiv.symm h.apexEdge.edge =
      simplicialJoinInl (Δ[1] : SSet.{u}) S ≫ κ :=
  Equiv.symm_apply_apply _ _

/-- Functors commute with the edge between the cone points. -/
theorem IsConstantConeMorphism.apexEdge_comp_edge {D : SSet.{u}} {x : C _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C}
    (h : IsConstantConeMorphism x q κ) (F : C ⟶ D) :
    (h.comp F).apexEdge.edge = (h.apexEdge.map F).edge := by
  rfl

/-- The constant cone maps to every limit cone with constant diagram. -/
theorem IsLimitDiagram.exists_isConstantConeMorphism [C.Quasicategory] {x : C _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} (hlim : IsLimitDiagram q)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) : ∃ κ, IsConstantConeMorphism x q κ := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) S ≫ q
  have hc : simplicialJoinInr (Δ[0] : SSet.{u}) S ≫ SSet.const x = p :=
    (SSet.comp_const _ _).trans hq.symm
  let v := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let v₀ := (simplicialOvercategoryVertexEquiv p).symm ⟨SSet.const x, hc⟩
  obtain ⟨e₁, he₀, he₁⟩ := LeanFormalizations.Quasicategories.IsFinal.exists_hom hlim v₀
  let e : Edge v₀ v := Edge.mk e₁ he₀ he₁
  have hK (i : Fin 2) (x : (simplicialOvercategory p) _⦋0⦌)
      (hx : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm x) :
      simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 S) ≫
        (simplicialOvercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm e.edge)).val =
          (simplicialOvercategoryVertexEquiv p x).val := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← hx,
      simplicialOvercategoryHomEquiv_naturality]
  exact ⟨_, (hK 1 v₀ e.δ_one_yonedaEquiv_symm).trans (by rw [Equiv.apply_symm_apply]),
    (hK 0 v e.δ_zero_yonedaEquiv_symm).trans (by rw [Equiv.apply_symm_apply])⟩

/-- The legs of a cone, composed with a morphism from the constant cone at `x`, are identities. -/
theorem IsConstantConeMorphism.homMk_apexEdge_comp {x : C _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C}
    (h : IsConstantConeMorphism x q κ) (k : S _⦋0⦌)
    {ev : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q)) x}
    (hev : SSet.yonedaEquiv.symm ev.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const k) ≫ q) :
    homMk h.apexEdge ≫ homMk ev = 𝟙 _ := by
  let i : (Δ[0] : SSet.{u}) ⟶ S := SSet.const k
  let κ' := simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ i) ≫ κ
  have hinr : simplicialJoinInr (Δ[1] : SSet.{u}) S ≫ κ = SSet.const x := by
    rw [← Category.id_comp (simplicialJoinInr (Δ[1] : SSet.{u}) S),
      ← simplicialJoinInr_naturality (stdSimplex.δ (1 : Fin 2)) (𝟙 S), Category.assoc, h.source,
      SSet.comp_const]
  let e := (simplicialOvercategoryHomEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) Δ[1]).symm
    ⟨κ', by rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hinr,
      SSet.comp_const]⟩
  have he : (simplicialOvercategoryHomEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) Δ[1] e).val =
      κ' := by rw [Equiv.apply_symm_apply]
  let E := Edge.mk' (SSet.yonedaEquiv e)
  have hface (j : Fin 2) : overVertexEdge x ((simplicialOvercategory _).δ j (SSet.yonedaEquiv e)) =
      (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ i) ≫
        simplicialJoinBifunctor.map (stdSimplex.δ j ×ₘ 𝟙 S) ≫ κ := by
    rw [overVertexEdge, simplicialOvercategoryVertexEquiv_apply_val,
      ← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply,
      simplicialOvercategoryHomEquiv_naturality, he]
    simp only [κ', ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
      Category.comp_id]
  rw [← HomotopyCategory.homMk_id]
  refine homMk_triangle_congr ?_ ?_ ?_ (overEdge_comp_homMk x E)
  · change (simplicialOvercategoryProjection _).app _ (SSet.yonedaEquiv e) = SSet.yonedaEquiv _
    rw [← SSet.yonedaEquiv_comp, simplicialOvercategoryProjection_homEquiv, he, ← Category.assoc,
      simplicialJoinInl_naturality, Category.id_comp]
  · apply SSet.yonedaEquiv.symm.injective
    rw [hev]
    refine (Equiv.symm_apply_apply _ _).trans ((hface 0).trans ?_)
    rw [h.target]
  · change SSet.yonedaEquiv (overVertexEdge x _) = _
    rw [hface 1, h.source, SSet.comp_const, SSet.comp_const, Edge.id_edge,
      ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) x, stdSimplex.yonedaEquiv_σ_comp,
      SSet.yonedaEquiv_const]

/-- If a homotopy group of `x` is trivial, then a limit cone for the corresponding sphere cotensor
exists, and it receives a morphism from the constant cone. -/
theorem HasTrivialHomotopyGroup.exists_isConstantConeMorphism [C.Quasicategory] {x : C _⦋0⦌}
    {n : ℕ} (hx : HasTrivialHomotopyGroup x n) :
    ∃ (q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C)
      (κ : simplicialJoin (Δ[1] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C),
        simplicialJoinInr _ _ ≫ q = SSet.const x ∧ IsLimitDiagram q ∧
          IsConstantConeMorphism x q κ := by
  obtain ⟨q, hq, hlim, -⟩ := hx
  obtain ⟨κ, hκ⟩ := hlim.exists_isConstantConeMorphism hq
  exact ⟨q, κ, hq, hlim, hκ⟩

end ConstantCones

/-! ### Maps from sphere cotensors in a slice -/

/-- The homotopy groups of an `n`-connective morphism are trivial below degree `n`. -/
theorem IsNConnective.hasTrivialHomotopyGroup {C : SSet.{u}} {x y : C _⦋0⦌} {f : Edge x y}
    {n : WithBot (WithTop ℕ)} (hf : IsNConnective n f) {j : ℕ}
    (hj : ((j : WithTop ℕ) : WithBot (WithTop ℕ)) < n) :
    HasTrivialHomotopyGroup (overcategoryVertex f) j := by
  cases n with
  | bot => exact absurd hj not_lt_bot
  | coe n => exact hf.2 j (WithBot.coe_lt_coe.1 hj)

section Spheres

private theorem comp_eqToHom_comp_eqToHom {D : Type*} [Category* D] {a b c d : D} (h : a ⟶ b)
    (e : b = c) (r : b ⟶ d) : (h ≫ eqToHom e) ≫ eqToHom e.symm ≫ r = h ≫ r := by
  simp

variable {C : SSet.{u}} [C.Quasicategory] {t y : C _⦋0⦌} {n : ℕ}
  {v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
  {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶
    simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}

/-- **Factorization through the evaluation in a slice.** Let `C` have pullbacks and a final object,
and let `v` be an object of `C_{/y}` whose homotopy group in degree `n` is trivial. Let `q` be a
limit cone in `C_{/y}` for the sphere cotensor of `v`, with evaluation `ev : a → v`. Then every
morphism in the homotopy category of `C` from the source of `a` to a `0`-truncated object `T` of `C`
factors through the image of `ev`. The object `T` need not lie over `y`. For `v` given by an edge
`f : x → y`, see `simplicialOvercategoryProjection_overcategoryVertex` for its source. -/
theorem HasTrivialHomotopyGroup.exists_map_evaluation_comp_eq
    (hp : IsCartesianFibration (arrowEndpoint C 1)) (ht : IsFinal C t)
    (hv : HasTrivialHomotopyGroup v n) (hq : simplicialJoinInr _ _ ≫ q = SSet.const v)
    (hlim : IsLimitDiagram q)
    {a : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌} {ev : Edge a v}
    (hev : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge n ≫ q)
    {T : C _⦋0⦌} (hT : IsTruncatedObject 0 T)
    (φ : HomotopyCategory.mk ((simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk T) :
    ∃ χ : HomotopyCategory.mk ((simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) v) ⟶ HomotopyCategory.mk T,
      homMk (ev.map (simplicialOvercategoryProjection _)) ≫ χ = φ := by
  let D := simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  let : D.Quasicategory := quasicategory_simplicialOvercategory _
  let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  obtain ⟨P, p, r, hpT, hlift⟩ := exists_truncated_projection hp ht y hT
  obtain ⟨h, hh₁, hh₂⟩ := hlift (homMk (overVertexEdgeStruct y a)) φ
  -- The map to the product is a map over `y`.
  have hP := simplicialOvercategoryProjection_overcategoryVertex p
  obtain ⟨g, hg⟩ : ∃ g : Edge a (overcategoryVertex p),
      homMk (g.map π) = h ≫ eqToHom (congrArg HomotopyCategory.mk hP.symm) := by
    let α : (overHomotopyFunctor y).obj (HomotopyCategory.mk a) ⟶
        (overHomotopyFunctor y).obj (HomotopyCategory.mk (overcategoryVertex p)) :=
      Over.homMk (h ≫ eqToHom (congrArg HomotopyCategory.mk hP.symm)) (by
        change (h ≫ eqToHom _) ≫ homMk (overVertexEdgeStruct y (overcategoryVertex p)) =
          homMk (overVertexEdgeStruct y a)
        rw [homMk_reindex (e' := p) hP rfl (overVertexEdgeStruct_overcategoryVertex_edge p), ← hh₁,
          eqToHom_refl, Category.comp_id]
        exact comp_eqToHom_comp_eqToHom h _ _)
    obtain ⟨k, hk⟩ := (overHomotopyFunctor y).map_surjective α
    obtain ⟨g, rfl⟩ : ∃ g : Edge a (overcategoryVertex p), homMk g = k :=
      exists_edge_of_homotopyCategory_hom k
    rw [overHomotopyFunctor_map_homMk] at hk
    exact ⟨g, congrArg (fun m ↦ m.left) hk⟩
  have hfin : IsFinal D (overcategoryVertex (Edge.id y)) := by
    rw [← isTruncatedObject_neg_two_iff_isFinal,
      ← isTruncatedMorphism_iff_isTruncatedObject_overcategory,
      isTruncatedMorphism_neg_two_iff_isIso, HomotopyCategory.homMk_id]
    infer_instance
  obtain ⟨χ, hχ⟩ := hv.exists_sphereEvaluation_comp_eq
    (isCartesianFibration_arrowTarget_simplicialOvercategory hp y) hfin hq hlim hev
    ((isTruncatedMorphism_iff_isTruncatedObject_overcategory 0 p).1 hpT) (homMk g)
  obtain ⟨c, rfl⟩ : ∃ c : Edge v (overcategoryVertex p), homMk c = χ :=
    exists_edge_of_homotopyCategory_hom χ
  have h' : homMk (ev.map π) ≫ homMk (c.map π) = homMk (g.map π) := by
    have h' := congrArg (mapHomotopyCategory π).map hχ
    simp only [Functor.map_comp, mapHomotopyCategory_map_homMk] at h'
    exact h'
  refine ⟨homMk (c.map π) ≫ eqToHom (congrArg HomotopyCategory.mk hP) ≫ r, ?_⟩
  rw [reassoc_of% h', hg, ← hh₂]
  exact comp_eqToHom_comp_eqToHom h _ _

/-- **Constant spheres are epimorphisms for discrete targets.** Let `C`, `v` and `q` be as in
`HasTrivialHomotopyGroup.exists_map_evaluation_comp_eq`, and let `κ` be a morphism from the constant
cone at `v` to `q`. It gives the constant spheres `v → v ^ Sⁿ` over `y`. Two morphisms from the
source of `v ^ Sⁿ` to a `0`-truncated object `T` of `C` which agree on the constant spheres are
equal in the homotopy category. -/
theorem HasTrivialHomotopyGroup.injective_constantSpheres_comp
    (hp : IsCartesianFibration (arrowEndpoint C 1)) (ht : IsFinal C t)
    (hv : HasTrivialHomotopyGroup v n) (hq : simplicialJoinInr _ _ ≫ q = SSet.const v)
    (hlim : IsLimitDiagram q)
    {κ : simplicialJoin (Δ[1] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    (hκ : IsConstantConeMorphism v q κ) {T : C _⦋0⦌} (hT : IsTruncatedObject 0 T) :
    Function.Injective fun φ : HomotopyCategory.mk ((simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) (SSet.yonedaEquiv
        (simplicialJoinInl (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ≫ q))) ⟶ HomotopyCategory.mk T ↦
      homMk (hκ.apexEdge.map (simplicialOvercategoryProjection _)) ≫ φ := by
  let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  intro φ φ' h
  let ev := sphereEvaluation q hq
  have hev : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge n ≫ q :=
    yonedaEquiv_symm_sphereEvaluation_edge q hq
  obtain ⟨χ, rfl⟩ := hv.exists_map_evaluation_comp_eq hp ht hq hlim hev hT φ
  obtain ⟨χ', rfl⟩ := hv.exists_map_evaluation_comp_eq hp ht hq hlim hev hT φ'
  have hs : homMk (hκ.apexEdge.map π) ≫ homMk (ev.map π) = 𝟙 _ := by
    have h' := congrArg (mapHomotopyCategory π).map (hκ.homMk_apexEdge_comp
      (LeanFormalizations.Quasicategories.boundaryLastVertex n) (hev.trans (Category.assoc _ _ _)))
    simp only [Functor.map_comp, mapHomotopyCategory_map_homMk, CategoryTheory.Functor.map_id] at h'
    exact h'
  dsimp only at h
  rw [reassoc_of% hs, reassoc_of% hs] at h
  rw [h]

end Spheres


end

end HigherToposTheory
