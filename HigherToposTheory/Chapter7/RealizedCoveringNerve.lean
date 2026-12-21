module

public import HigherToposTheory.Chapter7.CoveringNervePresheaf
public import HigherToposTheory.Chapter7.RelativeSingularPresheaf
public import HigherToposTheory.Chapter7.ParacompactOpenBasis
public import Mathlib.Topology.PartitionOfUnity

import Mathlib.Topology.CompactOpen
import Mathlib.Data.Finset.Sort

/-!
# The realized covering nerve over an open set

[HTT Lemma 7.1.3.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=715),
April 2017, p. 697. The relative realization uses the actual open–simplex
domains of the relative singular presheaf, with the quotient topology.
-/

public section

open CategoryTheory Convexity Filter Opposite TopologicalSpace Topology
open scoped Simplicial unitInterval

universe u

namespace HigherToposTheory
namespace RelativeRealization

variable {X : TopCat.{u}} {B : Set (Opens X)}

/-- An original presheaf simplex together with its open and degree. -/
abbrev Index (F : Bᵒᵖ ⥤ SSet.{u}) :=
  Σ V : B, Σ n : SimplexCategory, (F.obj (op V)).obj (op n)

/-- The disjoint union of all relative open–simplex domains. -/
abbrev Cells (F : Bᵒᵖ ⥤ SSet.{u}) :=
  Σ i : Index F, (i.1.1 : Opens X) × StdSimplex ℝ (Fin (i.2.1.len + 1))

/-- A point in the summand indexed by an open and a presheaf simplex. -/
def cell {F : Bᵒᵖ ⥤ SSet.{u}} (V : B) (n : SimplexCategory)
    (a : (F.obj (op V)).obj (op n))
    (z : (V.1 : Opens X) × StdSimplex ℝ (Fin (n.len + 1))) : Cells F :=
  ⟨⟨V, n, a⟩, z⟩

/-- The relation induced by restriction to a smaller open. -/
inductive OpenRelation (F : Bᵒᵖ ⥤ SSet.{u}) : Cells F → Cells F → Prop where
  | mk {V W : B} (f : V ⟶ W) (n : SimplexCategory)
      (a : (F.obj (op W)).obj (op n)) (x : V.1) (t : StdSimplex ℝ (Fin (n.len + 1))) :
      OpenRelation F (cell V n ((F.map f.op).app (op n) a) (x, t))
        (cell W n a (⟨x.1, leOfHom f x.2⟩, t))

/-- The relation induced by a map of finite ordinals. -/
inductive SimplexRelation (F : Bᵒᵖ ⥤ SSet.{u}) : Cells F → Cells F → Prop where
  | mk (V : B) {m n : SimplexCategory} (f : m ⟶ n)
      (a : (F.obj (op V)).obj (op n)) (x : V.1) (t : StdSimplex ℝ (Fin (m.len + 1))) :
      SimplexRelation F (cell V m ((F.obj (op V)).map f.op a) (x, t))
        (cell V n a (x, t.map f.toOrderHom))

/-- The generating relation of the relative realization quotient. -/
@[expose] def Relation (F : Bᵒᵖ ⥤ SSet.{u}) (a b : Cells F) : Prop :=
  OpenRelation F a b ∨ SimplexRelation F a b

/-- The quotient of the disjoint union of the open–simplex domains by the
presheaf restrictions and all simplex operators. -/
abbrev Space (F : Bᵒᵖ ⥤ SSet.{u}) := Quot (Relation F)

/-- The generating open–simplex map into relative realization. -/
noncomputable def ι (F : Bᵒᵖ ⥤ SSet.{u}) (V : B) (n : SimplexCategory)
    (a : (F.obj (op V)).obj (op n)) :
    C((V.1 : Opens X) × StdSimplex ℝ (Fin (n.len + 1)), Space F) :=
  ⟨fun z ↦ Quot.mk _ (cell V n a z), by
    apply isQuotientMap_quot_mk.continuous.comp
    change Continuous (Sigma.mk (⟨V, n, a⟩ : Index F) : _ → Cells F)
    exact continuous_sigmaMk⟩

theorem ι_restrict (F : Bᵒᵖ ⥤ SSet.{u}) {V W : B} (f : V ⟶ W) (n : SimplexCategory)
    (a : (F.obj (op W)).obj (op n)) (x : V.1) (t : StdSimplex ℝ (Fin (n.len + 1))) :
    ι F V n ((F.map f.op).app (op n) a) (x, t) =
      ι F W n a (⟨x.1, leOfHom f x.2⟩, t) :=
  Quot.sound (Or.inl (OpenRelation.mk f n a x t))

theorem ι_simplex (F : Bᵒᵖ ⥤ SSet.{u}) (V : B) {m n : SimplexCategory} (f : m ⟶ n)
    (a : (F.obj (op V)).obj (op n)) (x : V.1) (t : StdSimplex ℝ (Fin (m.len + 1))) :
    ι F V m ((F.obj (op V)).map f.op a) (x, t) =
      ι F V n a (x, t.map f.toOrderHom) :=
  Quot.sound (Or.inr (SimplexRelation.mk V f a x t))

/-- The base point of a relative realization class. -/
noncomputable def base (F : Bᵒᵖ ⥤ SSet.{u}) : C(Space F, X) where
  toFun := Quot.lift (fun z : Cells F ↦ (z.2.1 : X))
    (by
      rintro _ _ (h | h) <;> cases h <;> rfl)
  continuous_toFun := isQuotientMap_quot_mk.continuous_iff.mpr
    (continuous_sigma fun _ ↦ continuous_subtype_val.comp continuous_fst)

/-- The base of a quotient representative is its open coordinate. -/
theorem base_mk (F : Bᵒᵖ ⥤ SSet.{u}) (z : Cells F) :
    base F (Quot.mk _ z) = (z.2.1 : X) := by
  unfold base
  rfl

@[simp] theorem base_ι (F : Bᵒᵖ ⥤ SSet.{u}) (V : B) (n : SimplexCategory)
    (a : (F.obj (op V)).obj (op n))
    (z : V.1 × StdSimplex ℝ (Fin (n.len + 1))) :
    base F (ι F V n a z) = (z.1 : X) := by
  exact base_mk F (cell V n a z)

/-- The relative realization as an object of the original topological slice. -/
@[expose, implicit_reducible]
noncomputable def obj (F : Bᵒᵖ ⥤ SSet.{u}) : Over X :=
  Over.mk (TopCat.ofHom (base F))

/-- The inclusion of the chosen opens into the full category of opens. -/
@[expose] def inclusion (B : Set (Opens X)) : B ⥤ Opens X where
  obj V := V.1
  map f := homOfLE (leOfHom f)

private noncomputable def restrictHom {F : Bᵒᵖ ⥤ SSet.{u}} {p : Over X} (f : obj F ⟶ p) :
    F ⟶ (inclusion B).op ⋙ relativeSingularPresheaf p where
  app V :=
    { app n := ↾fun a ↦ ⟨f.left.hom.comp (ι F V.unop n.unop a), fun z ↦
        (ConcreteCategory.congr_hom (Over.w f) (ι F V.unop n.unop a z)).trans
          (base_ι F V.unop n.unop a z)⟩
      naturality m n k := by
        apply ConcreteCategory.hom_ext
        intro a
        apply Subtype.ext
        ext z
        exact congrArg (fun y ↦ f.left y) (ι_simplex F V.unop k.unop a z.1 z.2) }
  naturality V W k := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    ext z
    exact congrArg (fun y ↦ f.left y) (ι_restrict F k.unop n.unop a z.1 z.2)

private noncomputable def descend {F : Bᵒᵖ ⥤ SSet.{u}} {p : Over X}
    (η : F ⟶ (inclusion B).op ⋙ relativeSingularPresheaf p) : obj F ⟶ p := by
  let g (z : Cells F) := ((η.app (op z.1.1)).app (op z.1.2.1) z.1.2.2).val z.2
  let f : Space F → p.left := Quot.lift g (by
    rintro _ _ (⟨k, n, a, x, t⟩ | ⟨V, k, a, x, t⟩)
    ·
      exact congrArg (fun q : RelativeSingularSimplex p _ n ↦ q.val (x, t))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality k.op) (op n)) a)
    ·
      exact congrArg (fun q : RelativeSingularSimplex p V.1 _ ↦ q.val (x, t))
        (ConcreteCategory.congr_hom ((η.app (op V)).naturality k.op) a))
  refine Over.homMk (TopCat.ofHom ⟨f, isQuotientMap_quot_mk.continuous_iff.mpr
    (continuous_sigma fun i ↦ ((η.app (op i.1)).app (op i.2.1) i.2.2).val.continuous)⟩) ?_
  ext z
  induction z using Quot.ind with
  | _ z => exact ((η.app (op z.1.1)).app (op z.1.2.1) z.1.2.2).property z.2

/-- The quotient universal property against the mounted relative singular
presheaf. In the forward direction a slice map acts on every open–simplex
generator by postcomposition. -/
noncomputable def homEquiv (F : Bᵒᵖ ⥤ SSet.{u}) (p : Over X) :
    (obj F ⟶ p) ≃ (F ⟶ (inclusion B).op ⋙ relativeSingularPresheaf p) where
  toFun := restrictHom
  invFun := descend
  left_inv f := by
    apply Over.OverMorphism.ext
    ext z
    induction z using Quot.ind with
    | _ z => rfl
  right_inv η := by
    apply NatTrans.ext
    funext V
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    ext z
    rfl

@[simp] theorem homEquiv_apply (F : Bᵒᵖ ⥤ SSet.{u}) (p : Over X) (f : obj F ⟶ p)
    (V : B) (n : SimplexCategory) (a : (F.obj (op V)).obj (op n))
    (z : V.1 × StdSimplex ℝ (Fin (n.len + 1))) :
    (((homEquiv F p f).app (op V)).app (op n) a).val z = f.left (ι F V n a z) := by
  unfold homEquiv restrictHom
  rfl

end RelativeRealization

namespace RealizedCoveringNerve

noncomputable section

variable {X : TopCat.{u}} {B : Set (Opens X)} {J : Type u} [LinearOrder J]
variable (s : J → B)

abbrev Space := RelativeRealization.Space (coveringNervePresheaf s)

/-- The simplex whose vertices are the specified ordered tuple of cover indices. -/
def simplex {V : B} (n : SimplexCategory) (a : Fin (n.len + 1) →o J)
    (h : ∀ i, V.1 ≤ (s (a i)).1) : ((coveringNervePresheaf s).obj (op V)).obj (op n) :=
  (orderedSimplexEquiv n).symm ⟨fun i ↦ ⟨a i, h i⟩, a.monotone⟩

private def vertices {V : B} {n : SimplexCategory}
    (a : ((coveringNervePresheaf s).obj (op V)).obj (op n)) : Fin (n.len + 1) →o J :=
  ⟨fun i ↦ (orderedSimplexEquiv n a i).1, fun _ _ h ↦ (orderedSimplexEquiv n a).monotone h⟩

private theorem vertices_map {V : B} {m n : SimplexCategory} (f : m ⟶ n)
    (a : ((coveringNervePresheaf s).obj (op V)).obj (op n)) :
    vertices s (((coveringNervePresheaf s).obj (op V)).map f.op a) =
      (vertices s a).comp f.toOrderHom := rfl

@[simp] private theorem vertices_simplex {V : B} (n : SimplexCategory)
    (a : Fin (n.len + 1) →o J) (h : ∀ i, V.1 ≤ (s (a i)).1) :
    vertices s (simplex s n a h) = a := by
  ext i
  simp [vertices, simplex]
  rfl

/-- The given finite intersection of the cover opens in the original space. -/
@[expose]
def intersection (S : Finset J) : Opens X :=
  ⟨⋂ j ∈ S, ((s j).1 : Set X), isOpen_biInter_finset fun j _ ↦ (s j).1.isOpen⟩

omit [LinearOrder J] in
@[simp] theorem mem_intersection (S : Finset J) (x : X) :
    x ∈ intersection s S ↔ ∀ j ∈ S, x ∈ (s j).1 := by
  change x ∈ ⋂ j ∈ S, ((s j).1 : Set X) ↔ _
  simp

/-- Closure under the nonempty finite intersections used by this cover. -/
abbrev HasIntersections : Prop :=
  ∀ S : Finset J, S.Nonempty → intersection s S ∈ B

private def enumeration {S : Finset J} (hS : S.Nonempty) :
    Fin (S.card - 1 + 1) ≃o S :=
  S.orderIsoOfFin (Nat.sub_add_cancel (Finset.card_pos.mpr hS)).symm

/-- The finite barycentric chart is the actual generator over the intersection
of its vertices. -/
def chart (hB : HasIntersections s) (S : Finset J) (hS : S.Nonempty) :
    C(intersection s S × StdSimplex ℝ S, Space s) := by
  let e := enumeration hS
  let V : B := ⟨intersection s S, hB S hS⟩
  let a : Fin (S.card - 1 + 1) →o J :=
    ⟨fun i ↦ (e i).1, fun _ _ h ↦ e.monotone h⟩
  let A := simplex s (V := V) ⦋S.card - 1⦌ a
    (fun i _ hx ↦ (mem_intersection s S _).1 hx (e i).1 (e i).2)
  exact (RelativeRealization.ι _ V _ A).comp
    ((ContinuousMap.id _).prodMap ⟨_, StdSimplex.continuous_map ℝ e.symm⟩)

/-- The underlying barycentric weights of a point of the original quotient. -/
def weights : Space s → StdSimplex ℝ J :=
  Quot.lift (fun z ↦ z.2.2.map (vertices s z.1.2.2)) (by
    rintro _ _ (⟨f, n, a, x, t⟩ | ⟨V, f, a, x, t⟩)
    ·
      congr 1
    ·
      change t.map (vertices s (((coveringNervePresheaf s).obj (op V)).map f.op a)) =
        (t.map f.toOrderHom).map (vertices s a)
      rw [StdSimplex.map_map]
      rfl)

@[simp] theorem weights_ι (V : B) (n : SimplexCategory)
    (a : Fin (n.len + 1) →o J) (h : ∀ i, V.1 ≤ (s (a i)).1)
    (z : V.1 × StdSimplex ℝ (Fin (n.len + 1))) :
    weights s (RelativeRealization.ι _ V n (simplex s n a h) z) = z.2.map a := by
  change z.2.map (vertices s (simplex s n a h)) = _
  rw [vertices_simplex]

@[simp] theorem weights_chart (hB : HasIntersections s) (S : Finset J) (hS : S.Nonempty)
    (x : intersection s S) (t : StdSimplex ℝ S) :
    weights s (chart s hB S hS (x, t)) = t.map Subtype.val := by
  let e := enumeration hS
  let V : B := ⟨intersection s S, hB S hS⟩
  let a : Fin (S.card - 1 + 1) →o J := ⟨fun i ↦ (e i).1, fun _ _ h ↦ e.monotone h⟩
  let ha (i : Fin (S.card - 1 + 1)) : V.1 ≤ (s (a i)).1 :=
    fun _ hx ↦ (mem_intersection s S _).1 hx (e i).1 (e i).2
  change weights s (RelativeRealization.ι _ V _ (simplex s _ a ha) (x, t.map e.symm)) = _
  rw [weights_ι s V ⦋S.card - 1⦌ a ha (x, t.map e.symm), StdSimplex.map_map]
  congr 1
  funext i
  exact congrArg Subtype.val ((enumeration hS).apply_symm_apply i)

@[simp] theorem base_chart (hB : HasIntersections s) (S : Finset J) (hS : S.Nonempty)
    (x : intersection s S) (t : StdSimplex ℝ S) :
    RelativeRealization.base _ (chart s hB S hS (x, t)) = (x : X) := by
  exact RelativeRealization.base_ι _ ⟨intersection s S, hB S hS⟩ _ _
    (x, t.map (enumeration hS).symm)

private theorem eq_chart (hB : HasIntersections s) (S : Finset J) (hS : S.Nonempty)
    {V : B} {n : SimplexCategory} (a : ((coveringNervePresheaf s).obj (op V)).obj (op n))
    (z : V.1 × StdSimplex ℝ (Fin (n.len + 1)))
    (x : intersection s S) (hx : (x : X) = (z.1 : X))
    (h : ∀ i, vertices s a i ∈ S) :
    RelativeRealization.ι _ V n a z =
      chart s hB S hS (x, z.2.map (fun i ↦ (⟨vertices s a i, h i⟩ : S))) := by
  let e := enumeration hS
  let W : B := ⟨intersection s S, hB S hS⟩
  let f : n ⟶ ⦋S.card - 1⦌ := SimplexCategory.Hom.mk
    ⟨fun i ↦ e.symm ⟨vertices s a i, h i⟩,
      fun _ _ hij ↦ e.symm.monotone ((vertices s a).monotone hij)⟩
  let A := simplex s (V := W) ⦋S.card - 1⦌
    ⟨fun i ↦ (e i).1, fun _ _ h ↦ e.monotone h⟩
    (fun i _ hy ↦ (mem_intersection s S _).1 hy (e i).1 (e i).2)
  have hW : intersection s (Finset.image (vertices s a) Finset.univ) ∈ B :=
    hB _ ⟨vertices s a 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  -- The ordered tuple alone has its own representing intersection.
  let T : B := ⟨_, hW⟩
  let k : V ⟶ T := homOfLE (fun y hy ↦ (mem_intersection s _ y).2 (by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hj
    exact (orderedSimplexEquiv n a i).2 hy))
  let l : W ⟶ T := homOfLE (fun y hy ↦ (mem_intersection s _ y).2 (by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hj
    exact (mem_intersection s _ y).1 hy _ (h i)))
  let b := simplex s (V := T) n (vertices s a)
    (fun i y hy ↦ (mem_intersection s _ y).1 hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hk : ((coveringNervePresheaf s).map k.op).app (op n) b = a := by
    apply (orderedSimplexEquiv n).injective
    ext i
    rw [coveringNervePresheaf_map_apply]
    change vertices s b i = vertices s a i
    rw [vertices_simplex]
  have hl : ((coveringNervePresheaf s).map l.op).app (op n) b =
      ((coveringNervePresheaf s).obj (op W)).map f.op A := by
    apply (orderedSimplexEquiv n).injective
    ext i
    rw [coveringNervePresheaf_map_apply]
    change vertices s b i = vertices s (((coveringNervePresheaf s).obj (op W)).map f.op A) i
    rw [vertices_map, vertices_simplex, vertices_simplex]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨vertices s a i, h i⟩).symm
  change RelativeRealization.ι _ V n a z =
    RelativeRealization.ι _ W _ A (x, (z.2.map _).map e.symm)
  rw [StdSimplex.map_map]
  change RelativeRealization.ι _ V n a z = RelativeRealization.ι _ W _ A (x, z.2.map f.toOrderHom)
  rw [← RelativeRealization.ι_simplex _ W f A x z.2, ← hl, ← hk]
  rw [RelativeRealization.ι_restrict, RelativeRealization.ι_restrict]
  congr 1
  exact Prod.ext (Subtype.ext hx.symm) rfl

/-- The points of the relative realization are determined by their base point
and their finitely supported barycentric weights. -/
theorem ext (hB : HasIntersections s) {y z : Space s}
    (hx : RelativeRealization.base _ y = RelativeRealization.base _ z)
    (hw : weights s y = weights s z) : y = z := by
  classical
  induction y using Quot.ind with
  | _ y =>
    induction z using Quot.ind with
    | _ z =>
      obtain ⟨⟨V, n, a⟩, v, t⟩ := y
      obtain ⟨⟨W, m, b⟩, w, r⟩ := z
      let A := Finset.image (vertices s a) Finset.univ
      let D := Finset.image (vertices s b) Finset.univ
      let S := A ∪ D
      have hS : S.Nonempty :=
        ⟨vertices s a 0, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      change (v : X) = (w : X) at hx
      let x : intersection s S := ⟨v, (mem_intersection s S _).2 (by
        intro j hj
        rcases Finset.mem_union.1 hj with hj | hj
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hj
          exact (orderedSimplexEquiv n a i).2 v.2
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hj
          rw [hx]
          exact (orderedSimplexEquiv m b i).2 w.2)⟩
      change RelativeRealization.ι _ V n a (v, t) = RelativeRealization.ι _ W m b (w, r)
      rw [eq_chart s hB S hS a (v, t) x rfl
        (fun i ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
        eq_chart s hB S hS b (w, r) x hx
        (fun i ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
      apply congrArg (chart s hB S hS)
      refine Prod.ext rfl ?_
      apply StdSimplex.weights_inj.mp
      apply Finsupp.mapDomain_injective (f := (Subtype.val : S → J)) Subtype.val_injective
      change ((t.map _).map (Subtype.val : S → J)).weights =
        ((r.map _).map (Subtype.val : S → J)).weights
      rw [StdSimplex.map_map, StdSimplex.map_map]
      exact congrArg StdSimplex.weights hw

/-- The original projection of the realized nerve to the open being covered. -/
@[expose]
def projection {U : Opens X} (hs : ∀ i, (s i).1 ≤ U) :
    C(Space s, U) := by
  let p := RelativeRealization.base (coveringNervePresheaf s)
  have hp (z : Space s) : p z ∈ U := by
    induction z using Quot.ind with
    | _ z =>
      obtain ⟨⟨V, n, a⟩, x, t⟩ := z
      change RelativeRealization.base _ (Quot.mk _ (⟨⟨V, n, a⟩, x, t⟩ :
        RelativeRealization.Cells (coveringNervePresheaf s))) ∈ U
      rw [RelativeRealization.base_mk]
      exact hs _ ((orderedSimplexEquiv n a 0).2 x.2)
  exact ⟨fun z ↦ ⟨p z, hp z⟩, p.continuous.subtype_mk _⟩

/-- The literal projection is a morphism over the ambient space. -/
@[expose]
def π {U : Opens X} (hs : ∀ i, (s i).1 ≤ U) :
    RelativeRealization.obj (coveringNervePresheaf s) ⟶ Over.mk (Opens.inclusion' U) :=
  Over.homMk (TopCat.ofHom (projection s hs)) (by ext z; rfl)

@[simp] theorem projection_ι {U : Opens X} (hs : ∀ i, (s i).1 ≤ U)
    (V : B) (n : SimplexCategory) (a : ((coveringNervePresheaf s).obj (op V)).obj (op n))
    (z : V.1 × StdSimplex ℝ (Fin (n.len + 1))) :
    (projection s hs (RelativeRealization.ι _ V n a z) : X) = (z.1 : X) := by
  exact RelativeRealization.base_ι _ V n a z

/-- Under the relative realization universal property, the projection
corresponds to the augmentation that includes each generator open into the
original covered open, independently of the simplex parameter. -/
theorem homEquiv_π_apply {U : Opens X} (hs : ∀ i, (s i).1 ≤ U)
    (V : B) (n : SimplexCategory) (a : ((coveringNervePresheaf s).obj (op V)).obj (op n))
    (z : V.1 × StdSimplex ℝ (Fin (n.len + 1))) :
    (Over.mk (Opens.inclusion' U)).hom
      ((((RelativeRealization.homEquiv _ _ (π s hs)).app (op V)).app (op n) a).val z) =
      (z.1 : X) := by
  rw [RelativeRealization.homEquiv_apply]
  exact projection_ι s hs V n a z

/-- Barycentric points over the original base. The support consists of
cover members containing the base point. -/
abbrev Barycentric :=
  { p : X × StdSimplex ℝ J // ∀ j, p.2.weights j ≠ 0 → p.1 ∈ (s j).1 }

private theorem mem_of_weight_ne_zero (y : Space s) (j : J) (hj : (weights s y).weights j ≠ 0) :
    RelativeRealization.base _ y ∈ (s j).1 := by
  induction y using Quot.ind with
  | _ z =>
    change ((z.2.2.map (vertices s z.1.2.2)).weights) j ≠ 0 at hj
    have hr : j ∈ Set.range (vertices s z.1.2.2) := by
      by_contra h
      exact hj (Finsupp.mapDomain_of_notMem_range _ _ h)
    obtain ⟨i, rfl⟩ := hr
    exact (orderedSimplexEquiv _ z.1.2.2 i).2 z.2.1.2

/-- The barycentric description is a bijection on the original quotient,
commuting with the original map to the base. -/
def barycentricEquiv (hB : HasIntersections s) : Space s ≃ Barycentric s :=
  Equiv.ofBijective (fun y ↦ ⟨(RelativeRealization.base _ y, weights s y),
      mem_of_weight_ne_zero s y⟩)
    ⟨fun _ _ h ↦ ext s hB (congrArg (fun p : Barycentric s ↦ p.1.1) h)
      (congrArg (fun p : Barycentric s ↦ p.1.2) h), by
      intro ⟨⟨x, w⟩, hw⟩
      let S := w.weights.support
      have hS : S.Nonempty := w.support_weights_nonempty
      have hxs : x ∈ intersection s S := (mem_intersection s S x).2
        (fun j hj ↦ hw j (Finsupp.mem_support_iff.1 hj))
      obtain ⟨t, ht⟩ := (StdSimplex.mem_range_map_iff (Subtype.val : S → J) w).2 (by
        intro j hj
        exact Finsupp.notMem_support_iff.1 (fun h ↦ hj ⟨⟨j, h⟩, rfl⟩))
      refine ⟨chart s hB S hS (⟨x, hxs⟩, t), Subtype.ext (Prod.ext rfl ?_)⟩
      exact (weights_chart s hB S hS _ _).trans ht⟩

@[simp] theorem base_barycentricEquiv_symm (hB : HasIntersections s) (p : Barycentric s) :
    RelativeRealization.base _ ((barycentricEquiv s hB).symm p) = p.1.1 :=
  congrArg (fun q : Barycentric s ↦ q.1.1) ((barycentricEquiv s hB).apply_symm_apply p)

@[simp] theorem weights_barycentricEquiv_symm (hB : HasIntersections s) (p : Barycentric s) :
    weights s ((barycentricEquiv s hB).symm p) = p.1.2 :=
  congrArg (fun q : Barycentric s ↦ q.1.2) ((barycentricEquiv s hB).apply_symm_apply p)

private theorem continuous_weight (j : J) :
    Continuous (fun z : Space s ↦ (weights s z).weights j) := by
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  apply continuous_sigma
  intro i
  exact (StdSimplex.continuous_weights_apply ℝ j).comp
    ((StdSimplex.continuous_map ℝ (vertices s i.2.2)).comp continuous_snd)

/-- The finite-intersection charts detect continuity for the original quotient
topology. Every original generator factors through the chart of its finite
set of vertices. -/
theorem continuous_iff_chart (hB : HasIntersections s) {Y : Type*} [TopologicalSpace Y]
    (g : Space s → Y) :
    Continuous g ↔ ∀ (S : Finset J) (hS : S.Nonempty), Continuous (g ∘ chart s hB S hS) := by
  classical
  refine ⟨fun hg S hS ↦ hg.comp (chart s hB S hS).continuous, fun hg ↦ ?_⟩
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  apply continuous_sigma
  rintro ⟨V, n, a⟩
  let S := Finset.image (vertices s a) Finset.univ
  have hi (i : Fin (n.len + 1)) : vertices s a i ∈ S :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hS : S.Nonempty := ⟨_, hi 0⟩
  let q (x : V.1) : intersection s S := ⟨x, (mem_intersection s S _).2 (by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hj
    exact (orderedSimplexEquiv n a i).2 x.2)⟩
  have hq : Continuous q := continuous_subtype_val.subtype_mk _
  exact ((hg S hS).comp ((hq.comp continuous_fst).prodMk
    ((StdSimplex.continuous_map ℝ (fun i ↦ (⟨vertices s a i, hi i⟩ : S))).comp
      continuous_snd))).congr (fun z ↦ congrArg g (eq_chart s hB S hS a z (q z.1) rfl hi).symm)

private theorem continuousAt_of_finite_support (hB : HasIntersections s)
    {Y : Type*} [TopologicalSpace Y] {f : Y → Space s} {y : Y}
    (hb : Continuous (RelativeRealization.base _ ∘ f))
    (hw : ∀ j, Continuous (fun z ↦ (weights s (f z)).weights j))
    {S : Finset J}
    (h : ∀ᶠ z in 𝓝 y, RelativeRealization.base _ (f z) ∈ intersection s S ∧
      ∀ j ∉ S, (weights s (f z)).weights j = 0) : ContinuousAt f y := by
  let N := {z | RelativeRealization.base _ (f z) ∈ intersection s S ∧
    ∀ j ∉ S, (weights s (f z)).weights j = 0}
  have hy : y ∈ N := mem_of_mem_nhds h
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := (weights s (f y)).support_weights_nonempty
    exact ⟨i, by
      by_contra hs
      exact Finsupp.mem_support_iff.1 hi (hy.2 i hs)⟩
  have ht (z : N) : ∃ t : StdSimplex ℝ S, t.map Subtype.val = weights s (f z) :=
    (StdSimplex.mem_range_map_iff (Subtype.val : S → J) _).2
      (fun i hi ↦ z.2.2 i (fun hs ↦ hi ⟨⟨i, hs⟩, rfl⟩))
  let t (z : N) := (ht z).choose
  have htw (z : N) (i : S) : (t z).weights i = (weights s (f z)).weights i := by
    rw [← (ht z).choose_spec]
    exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ i).symm
  have hct : Continuous t := by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ S).continuous_iff.mpr
    exact continuous_pi
      (fun i ↦ ((hw i).comp continuous_subtype_val).congr (fun z ↦ (htw z i).symm))
  let b (z : N) : intersection s S := ⟨RelativeRealization.base _ (f z), z.2.1⟩
  have hcb : Continuous b := (hb.comp continuous_subtype_val).subtype_mk _
  have hc : Continuous (N.domRestrict f) :=
    ((chart s hB S hS).continuous.comp (hcb.prodMk hct)).congr (fun z ↦
      ext s hB rfl ((weights_chart s hB S hS _ _).trans (ht z).choose_spec))
  exact ((continuousOn_iff_continuous_domRestrict.mpr hc) y hy).continuousAt h

variable {U : Opens X}

/-- The members of the original cover pulled back to the subtype of the open. -/
@[expose]
def coverOn (i : J) : Set U := Subtype.val ⁻¹' ((s i).1 : Set X)

omit [LinearOrder J] in
private theorem isOpen_coverOn (i : J) : IsOpen (coverOn (U := U) s i) :=
  (s i).1.isOpen.preimage continuous_subtype_val

variable (ρ : PartitionOfUnity J U)

private def partitionWeights (x : U) : StdSimplex ℝ J where
  weights := Finsupp.ofSupportFinite (fun j ↦ ρ j x) (ρ.locallyFinite.point_finite x)
  nonneg j := ρ.nonneg j x
  total := ρ.sum_finsupport (Set.mem_univ x)

omit [LinearOrder J] in
private theorem partition_mem (hρ : ρ.IsSubordinate (coverOn s)) (x : U) (j : J)
    (hj : (partitionWeights ρ x).weights j ≠ 0) : (x : X) ∈ (s j).1 :=
  hρ j (subset_closure hj)

variable (hB : HasIntersections s) (hρ : ρ.IsSubordinate (coverOn s))

private def partitionPoint (x : U) : Barycentric s :=
  ⟨(x, partitionWeights ρ x), partition_mem s ρ hρ x⟩

/-- The section obtained from the weights of the supplied partition of unity. -/
def sectionMap : C(U, Space s) := by
  let f (x : U) := (barycentricEquiv s hB).symm (partitionPoint s ρ hρ x)
  refine ⟨f, continuous_iff_continuousAt.mpr fun x ↦ ?_⟩
  obtain ⟨S, N, hN, hb, hw⟩ :=
    PartitionOfUnity.exists_finset_nhds_support_subset hρ (isOpen_coverOn s) x
  apply continuousAt_of_finite_support s hB (S := S)
  · exact continuous_subtype_val.congr
      (fun z ↦ (base_barycentricEquiv_symm s hB (partitionPoint s ρ hρ z)).symm)
  · intro j
    exact (ρ j).continuous.congr (fun z ↦ congrArg (fun w : StdSimplex ℝ J ↦ w.weights j)
      (weights_barycentricEquiv_symm s hB (partitionPoint s ρ hρ z)).symm)
  · filter_upwards [hN] with z hz
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [base_barycentricEquiv_symm]
      exact (mem_intersection s S _).2 (fun j hj ↦ Set.mem_iInter₂.1 (hb hz) j hj)
    · rw [weights_barycentricEquiv_symm]
      by_contra h
      exact hj (hw z hz h)

@[simp] theorem weights_sectionMap (x : U) (j : J) :
    (weights s (sectionMap s ρ hB hρ x)).weights j = ρ j x :=
  congrArg (fun w : StdSimplex ℝ J ↦ w.weights j)
    (weights_barycentricEquiv_symm s hB (partitionPoint s ρ hρ x))

/-- The partition section is a map in the original topological slice. -/
def sectionOver : Over.mk (Opens.inclusion' U) ⟶ RelativeRealization.obj (coveringNervePresheaf s) :=
  Over.homMk (TopCat.ofHom (sectionMap s ρ hB hρ)) (by
    ext x
    exact base_barycentricEquiv_symm s hB (partitionPoint s ρ hρ (x : U)))

@[simp] theorem sectionOver_π (hs : ∀ i, (s i).1 ≤ U) :
    sectionOver s ρ hB hρ ≫ π s hs = 𝟙 _ := by
  apply Over.OverMorphism.ext
  ext x
  exact Subtype.ext (base_barycentricEquiv_symm s hB (partitionPoint s ρ hρ (x : U)))

private def straightWeights (r : I) (a b : StdSimplex ℝ J) : StdSimplex ℝ J :=
  convexCombPair (1 - (r : ℝ)) (r : ℝ) (sub_nonneg.mpr r.2.2) r.2.1
    (sub_add_cancel _ _) a b

omit [LinearOrder J] in
@[simp] private theorem straightWeights_apply (r : I) (a b : StdSimplex ℝ J) (j : J) :
    (straightWeights r a b).weights j = (1 - (r : ℝ)) * a.weights j + (r : ℝ) * b.weights j := by
  simp [straightWeights, smul_eq_mul]

variable (hs : ∀ i, (s i).1 ≤ U)

private def straightPoint (z : Space s) (r : I) : Barycentric s :=
  ⟨(RelativeRealization.base _ z, straightWeights r (weights s z)
    (partitionWeights ρ (projection s hs z))), fun j hj ↦ by
      by_cases h : (weights s z).weights j = 0
      · apply partition_mem s ρ hρ (projection s hs z) j
        intro h'
        exact hj (by simp [h, h'])
      · exact mem_of_weight_ne_zero s z j h⟩

/-- Straight-line homotopy inside each fiber, with its original realization
topology. The product with the compact interval preserves the quotient test. -/
def homotopy : C(Space s × I, Space s) := by
  classical
  let F := coveringNervePresheaf s
  let H (p : Space s × I) := (barycentricEquiv s hB).symm (straightPoint s ρ hρ hs p.1 p.2)
  have hb (p : Space s × I) : RelativeRealization.base _ (H p) =
      RelativeRealization.base _ p.1 :=
    base_barycentricEquiv_symm s hB (straightPoint s ρ hρ hs p.1 p.2)
  have hw (p : Space s × I) (j : J) : (weights s (H p)).weights j =
      (1 - (p.2 : ℝ)) * (weights s p.1).weights j + (p.2 : ℝ) * ρ j (projection s hs p.1) :=
    (congrArg (fun w : StdSimplex ℝ J ↦ w.weights j)
      (weights_barycentricEquiv_symm s hB (straightPoint s ρ hρ hs p.1 p.2))).trans
        (straightWeights_apply _ _ _ _)
  refine ⟨H, isQuotientMap_quot_mk.continuous_lift_prod_left ?_⟩
  let e : RelativeRealization.Cells F × I ≃ₜ Σ i : RelativeRealization.Index F,
      (i.1.1 × StdSimplex ℝ (Fin (i.2.1.len + 1))) × I := Homeomorph.sigmaProdDistrib
  refine (show Continuous (fun z : Σ i : RelativeRealization.Index F,
      (i.1.1 × StdSimplex ℝ (Fin (i.2.1.len + 1))) × I ↦
        H (Quot.mk _ (⟨z.1, z.2.1⟩ : RelativeRealization.Cells F), z.2.2)) from ?_).comp
    e.continuous
  apply continuous_sigma
  rintro ⟨V, n, a⟩
  let q (z : (V.1 × StdSimplex ℝ (Fin (n.len + 1))) × I) :=
    (RelativeRealization.ι F V n a z.1, z.2)
  have hq : Continuous q :=
    ((RelativeRealization.ι F V n a).continuous.comp continuous_fst).prodMk continuous_snd
  have hp : Continuous (fun z ↦ projection s hs (q z).1) :=
    (projection s hs).continuous.comp hq.fst
  change Continuous (H ∘ q)
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨T, N, hN, hNb, hNw⟩ :=
    PartitionOfUnity.exists_finset_nhds_support_subset hρ (isOpen_coverOn s)
      (projection s hs (q z).1)
  let S := Finset.image (vertices s a) Finset.univ ∪ T
  apply continuousAt_of_finite_support s hB (S := S)
  · exact ((RelativeRealization.base F).continuous.comp hq.fst).congr (fun z ↦ (hb (q z)).symm)
  · intro j
    have ht : Continuous (fun z ↦ ((q z).2 : ℝ)) := continuous_subtype_val.comp hq.snd
    exact (((continuous_const.sub ht).mul ((continuous_weight s j).comp hq.fst)).add
      (ht.mul ((ρ j).continuous.comp hp))).congr (fun z ↦ (hw (q z) j).symm)
  · filter_upwards [hp.continuousAt.preimage_mem_nhds hN] with w hwN
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [Function.comp_apply, hb, mem_intersection]
      intro j hj
      rcases Finset.mem_union.1 hj with hj | hj
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hj
        exact (orderedSimplexEquiv n a i).2 w.1.1.2
      · exact Set.mem_iInter₂.1 (hNb hwN) j hj
    · have hjA : j ∉ Set.range (vertices s a) := by
        rintro ⟨i, rfl⟩
        exact hj (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      have h₁ : (weights s (q w).1).weights j = 0 := Finsupp.mapDomain_of_notMem_range _ _ hjA
      have h₂ : ρ j (projection s hs (q w).1) = 0 := by
        by_contra h
        exact hj (Finset.mem_union_right _ (hNw _ hwN h))
      rw [Function.comp_apply, hw, h₁, h₂]
      simp

/-- Each weight interpolates linearly between the original weight and the
weight of the partition at the same base point. -/
theorem homotopy_weight (z : Space s) (r : I) (j : J) :
    (weights s (homotopy s ρ hB hρ hs (z, r))).weights j =
      (1 - (r : ℝ)) * (weights s z).weights j + (r : ℝ) * ρ j (projection s hs z) :=
  (congrArg (fun w : StdSimplex ℝ J ↦ w.weights j)
    (weights_barycentricEquiv_symm s hB _)).trans (straightWeights_apply _ _ _ _)

@[simp] theorem projection_homotopy (z : Space s) (r : I) :
    projection s hs (homotopy s ρ hB hρ hs (z, r)) = projection s hs z :=
  Subtype.ext (base_barycentricEquiv_symm s hB (straightPoint s ρ hρ hs z r))

/-- The cylinder used for fiberwise homotopies over the ambient space. -/
@[expose, implicit_reducible]
def cylinder (p : Over X) : Over X :=
  Over.mk (TopCat.ofHom (p.hom.hom.comp (ContinuousMap.fst : C(p.left × I, p.left))))

/-- The straight-line homotopy as a morphism of the original topological slice. -/
def homotopyOver : cylinder (RelativeRealization.obj (coveringNervePresheaf s)) ⟶
    RelativeRealization.obj (coveringNervePresheaf s) :=
  Over.homMk (TopCat.ofHom (homotopy s ρ hB hρ hs)) (by
    ext z
    exact base_barycentricEquiv_symm s hB _)

@[simp] theorem homotopy_zero (z : Space s) : homotopy s ρ hB hρ hs (z, 0) = z := by
  apply ext s hB (base_barycentricEquiv_symm s hB _)
  rw [show weights s (homotopy s ρ hB hρ hs (z, 0)) = (straightPoint s ρ hρ hs z 0).1.2
    from weights_barycentricEquiv_symm s hB _]
  ext j
  simp [straightPoint]

@[simp] theorem homotopy_one (z : Space s) :
    homotopy s ρ hB hρ hs (z, 1) = sectionMap s ρ hB hρ (projection s hs z) := by
  apply ext s hB ((base_barycentricEquiv_symm s hB (straightPoint s ρ hρ hs z 1)).trans
    (base_barycentricEquiv_symm s hB (partitionPoint s ρ hρ (projection s hs z))).symm)
  rw [weights_barycentricEquiv_symm, weights_barycentricEquiv_symm]
  ext j
  simp [straightPoint, partitionPoint]

/-- A section and a fiberwise homotopy from the identity to the section
composed with the original projection in the topological slice. -/
structure HasFiberwiseContraction (hs : ∀ i, (s i).1 ≤ U) where
  sectionHom : Over.mk (Opens.inclusion' U) ⟶ RelativeRealization.obj (coveringNervePresheaf s)
  section_comp : sectionHom ≫ π s hs = 𝟙 _
  homotopyHom : cylinder (RelativeRealization.obj (coveringNervePresheaf s)) ⟶
    RelativeRealization.obj (coveringNervePresheaf s)
  at_zero (z : Space s) : homotopyHom.left (z, 0) = z
  at_one (z : Space s) : homotopyHom.left (z, 1) = sectionHom.left ((π s hs).left z)

/-- The contraction for a supplied subordinate partition works without a
separation or paracompactness hypothesis. -/
def contractionOfPartition : HasFiberwiseContraction s hs where
  sectionHom := sectionOver s ρ hB hρ
  section_comp := sectionOver_π s ρ hB hρ hs
  homotopyHom := homotopyOver s ρ hB hρ hs
  at_zero := homotopy_zero s ρ hB hρ hs
  at_one := homotopy_one s ρ hB hρ hs

/-- **HTT Lemma 7.1.3.13.** The projection of the original relative realization
of an arbitrarily ordered open cover is a homotopy equivalence over the
ambient space. The covered open is paracompact Hausdorff, as in the
normality and singleton-separation argument in §7.1.1. -/
theorem projection_homotopyEquivalence [T2Space U] [ParacompactSpace U]
    (hB : HasIntersections s) (hs : ∀ i, (s i).1 ≤ U)
    (hc : ∀ x : U, ∃ i, (x : X) ∈ (s i).1) : Nonempty (HasFiberwiseContraction s hs) := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (X := U) isClosed_univ
    (coverOn s) (isOpen_coverOn s) (fun x _ ↦ Set.mem_iUnion.2 (hc x))
  exact ⟨contractionOfPartition s ρ hB hρ hs⟩

/-- The Book's open Fσ basis supplies the finite intersections and
paracompactness used by the printed specialization. -/
theorem projection_homotopyEquivalence_paracompactOpenBasis [T2Space X] [ParacompactSpace X]
    {U : Opens X} (hU : (U : Set X) ∈ paracompactOpenBasis X)
    (s : J → Subtype (fun V : Opens X ↦ (V : Set X) ∈ paracompactOpenBasis X))
    (hs : ∀ i, (s i).1 ≤ U) (hc : ∀ x : U, ∃ i, (x : X) ∈ (s i).1) :
    Nonempty (HasFiberwiseContraction
      (B := Set.ofPred (fun V : Opens X ↦ (V : Set X) ∈ paracompactOpenBasis X)) s hs) := by
  let : ParacompactSpace U := paracompactSpace_of_mem_paracompactOpenBasis hU
  exact projection_homotopyEquivalence
    (B := Set.ofPred (fun V : Opens X ↦ (V : Set X) ∈ paracompactOpenBasis X)) (U := U) s (fun S _ ↦
    biInter_finset_mem_paracompactOpenBasis S (fun j ↦ ((s j).1 : Set X))
      (fun j _ ↦ (s j).2)) hs hc

end
end RealizedCoveringNerve
end HigherToposTheory
