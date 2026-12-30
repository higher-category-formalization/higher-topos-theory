module

import HigherToposTheory.Chapter1.ReedyOpposite
import HigherToposTheory.Chapter1.ReedySimplexCategory
import HigherToposTheory.Chapter5.ReedyInfinityLatching
import HigherToposTheory.Chapter5.ReedyInfinityStageExtension
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories

/-!
# Simplicial objects of an ∞-category up to a finite degree

The opposite of the simplex category has the good filtration by degree. The distinguished
endomorphisms of each object are identities, so the corrected HTT Remark A.2.9.16 applies. A
simplicial object up to degree `n` of an ∞-category is a simplicial object up to degree `n - 1`
with a factorization of the canonical edge from its `n`-th latching object to its `n`-th matching
object.

The simplex category is small in the lowest universe, so the statement is for `C : SSet.{0}`.

Without the hypothesis on endomorphisms both uniqueness and existence of the extension can fail,
even for diagrams of sets.

* Uniqueness (`exists_not_categoricalEquivalences_stageExtensionsRestrict`). Take the additive
  monoid of natural numbers as a category with one object, with every map on the left and the
  identity on the right. The trivial action on a set with two elements and the action that
  exchanges them have the same restriction to the join, but there is no equivariant map from the
  first to the second.
* Existence (`exists_not_mem_range_stageExtensionsRestrict`). Take objects `a` and `j`, two arrows
  `f₀, f₁ : a ⟶ j` and an endomorphism `g` of `j` with `g ∘ g = g` and `g ∘ f₀ = g ∘ f₁ = f₁`. The
  left maps are the endomorphisms and the right maps are the identities, `f₀` and `f₁`. Let the
  value at `a` and at the cone point be a set with two elements, let `f₀` act by a constant map
  and `f₁` by the identity. This is a diagram over the join. An extension would write the identity
  as the constant map followed by the action of `g`.
-/

namespace HigherToposTheory.Examples.ReedyInfinityStageExtension

/-! The finite data of the second counterexample. -/

private inductive Obj : Type 1
  | a
  | j

/-- The arrows of the category with objects `a` and `j`, two arrows from `a` to `j`, and one
idempotent endomorphism of `j` besides the identities. -/
private inductive Arr : Obj → Obj → Type 1
  | idA : Arr .a .a
  | f₀ : Arr .a .j
  | f₁ : Arr .a .j
  | idJ : Arr .j .j
  | g : Arr .j .j

/-- Composition with `g ∘ g = g` and `g ∘ f₀ = g ∘ f₁ = f₁`. -/
private def Arr.comp : ∀ {x y z : Obj}, Arr x y → Arr y z → Arr x z
  | _, _, _, .idA, k => k
  | _, _, _, .f₀, .idJ => .f₀
  | _, _, _, .f₀, .g => .f₁
  | _, _, _, .f₁, .idJ => .f₁
  | _, _, _, .f₁, .g => .f₁
  | _, _, _, .idJ, k => k
  | _, _, _, .g, .idJ => .g
  | _, _, _, .g, .g => .g

private def IsLeft : ∀ {x y : Obj}, Arr x y → Prop
  | _, _, .f₀ => False
  | _, _, .f₁ => False
  | _, _, _ => True

private def IsRight : ∀ {x y : Obj}, Arr x y → Prop
  | _, _, .g => False
  | _, _, _ => True

/-- The map of sets that the arrow `f₀` should induce is constant, all others are identities. -/
private def value : ∀ {x y : Obj}, Arr x y → Bool → Bool
  | _, _, .f₀ => fun _ ↦ false
  | _, _, _ => id

private def objStage : Obj → Set.Iio (2 : Ordinal.{1})
  | .a => ⟨0, Set.mem_Iio.2 two_pos⟩
  | .j => ⟨1, Set.mem_Iio.2 one_lt_two⟩

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet Opposite
open HigherToposTheory ReedyCategory
open scoped Simplicial CategoryTheory.Prod CategoryTheory.Join

noncomputable section

section SimplicialObjects

private abbrev R : ReedyCategory SimplexCategoryᵒᵖ := simplexReedyCategory.op

private theorem nat_lt_omega0 (n : ℕ) : (n : Ordinal) < Ordinal.omega0 :=
  Ordinal.lt_omega0.2 ⟨n, rfl⟩

/-- The filtration of the opposite simplex category by degree. -/
private def degreeFiltration : GoodFiltration R where
  length := Ordinal.omega0
  stage :=
    { toFun := fun n ↦ ⟨(n.unop.len : Ordinal), nat_lt_omega0 n.unop.len⟩
      invFun := fun β ↦ op ⦋(Ordinal.lt_omega0.1 β.property).choose⦌
      left_inv := fun n ↦ by
        exact congrArg op (SimplexCategory.ext
          (Nat.cast_injective (Ordinal.lt_omega0.1 (nat_lt_omega0 n.unop.len)).choose_spec.symm))
      right_inv := fun β ↦ by
        apply Subtype.ext
        exact (Ordinal.lt_omega0.1 β.property).choose_spec.symm }
  strictMono := by
    intro a b h
    have hlt : a.unop.len < b.unop.len := by
      induction h with
      | single step =>
        exact SimplexCategory.reedyStructure.deg_lt_of_reedyStep (reedyStep_op_iff.1 step)
      | tail _ step ih =>
        exact ih.trans
          (SimplexCategory.reedyStructure.deg_lt_of_reedyStep (reedyStep_op_iff.1 step))
    exact Nat.cast_lt.mpr hlt

/-- The stage that adjoins the simplices of degree `n`. -/
private abbrev degreeStage (n : ℕ) : Set.Iio degreeFiltration.length := ⟨n, nat_lt_omega0 n⟩

private theorem adjoined_degreeStage (n : ℕ) :
    degreeFiltration.adjoined (degreeStage n) = op ⦋n⦌ :=
  degreeFiltration.stage.symm_apply_eq.2 rfl

/-- The two subcategories at this stage consist of the degrees less than `n` and at most `n`. -/
private theorem earlier_and_atStage_iff (n : ℕ) (a : SimplexCategoryᵒᵖ) :
    (degreeFiltration.earlier (degreeStage n) a ↔ a.unop.len < n) ∧
      (degreeFiltration.atStage (degreeStage n) a ↔ a.unop.len ≤ n) :=
  ⟨Nat.cast_lt, Nat.cast_le⟩

private theorem left_endomorphism {a : SimplexCategory} (f : a ⟶ a)
    (hf : simplexReedyCategory.left f) : f = 𝟙 a := by
  obtain ⟨_⟩ := SimplexCategory.reedyStructure.identities_of_prop₁_of_eq hf rfl
  rfl

private theorem right_endomorphism {a : SimplexCategory} (f : a ⟶ a)
    (hf : simplexReedyCategory.right f) : f = 𝟙 a := by
  obtain ⟨_⟩ := SimplexCategory.reedyStructure.identities_of_prop₂_of_eq hf rfl
  rfl

private theorem distinguished_endomorphism (n : ℕ) (g : degreeFiltration.Endo (degreeStage n))
    (hg : R.left g ∨ R.right g) : g = 𝟙 _ :=
  Quiver.Hom.unop_inj (hg.elim (right_endomorphism g.unop) (left_endomorphism g.unop))

/-- Let `X` be a simplicial object up to degree `n - 1` of an ∞-category, `ℓ` a colimit cone
of `X` over the slice whose restriction to the latching index is a colimit cone, and `m` a cone
whose restriction to the matching index is a limit cone. The factorizations `L ⟶ c ⟶ M` of the
canonical edge are categorically equivalent to the extensions of `X` to degree `n`, and the
extension that corresponds to `L ⟶ c ⟶ M` restricts to `X` and has the value `c` in degree `n`. -/
theorem exists_equivalence_factorizations_extensions {C : SSet.{0}} [C.Quasicategory] (n : ℕ)
    (X : nerve (degreeFiltration.Lower (degreeStage n)) ⟶ C)
    (ℓ : simplicialJoin (degreeFiltration.incomingNerve (degreeStage n)) (Δ[0] : SSet.{0}) ⟶ C)
    (hℓ : simplicialJoinInl _ _ ≫ ℓ =
      nerveMap (degreeFiltration.incomingMid (degreeStage n)) ≫ X)
    (cℓ : IsColimitDiagram (simplicialJoinBifunctor.map
      (nerveMap (degreeFiltration.latchingToIncoming (degreeStage n)) ×ₘ
        𝟙 (Δ[0] : SSet.{0})) ≫ ℓ))
    (m : simplicialJoin (Δ[0] : SSet.{0}) (degreeFiltration.outgoingNerve (degreeStage n)) ⟶ C)
    (hm : simplicialJoinInr _ _ ≫ m =
      nerveMap (degreeFiltration.outgoingMid (degreeStage n)) ≫ X)
    (cm : IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{0}) ×ₘ
      nerveMap (degreeFiltration.matchingToOutgoing (degreeStage n))) ≫ m)) :
    ∃ Z, IsLatchingMatchingDiagram (degreeFiltration.lowerJoinMap (degreeStage n) ≫ X) ℓ m Z ∧
      ∃ Φ : twoSidedSlice (latchingMatchingEdge Z) ⟶
          degreeFiltration.stageExtensions (degreeStage n) X,
        categoricalEquivalences Φ ∧
          ∀ c : (Δ[0] : SSet.{0}) ⟶ twoSidedSlice (latchingMatchingEdge Z),
            ∃ Y : nerve (degreeFiltration.Stage (degreeStage n)) ⟶ C,
              (diagramExtensionsVertexEquiv _ X (yonedaEquiv (c ≫ Φ))).val = Y ∧
              nerveMap (degreeFiltration.lowerToStage (degreeStage n)) ≫ Y = X ∧
              degreeFiltration.stageStarVertex (degreeStage n) ≫ Y =
                c ≫ twoSidedSliceProjection (latchingMatchingEdge Z) := by
  let F := degreeFiltration
  let β := degreeStage n
  obtain ⟨⟨Z, hZ⟩, h⟩ := F.exists_categoricalEquivalence_factorizations_stageExtensions β
    (distinguished_endomorphism n) X ℓ hℓ ((F.isColimitDiagram_latchingIndex_iff β ℓ).1 cℓ)
    m hm ((F.isLimitDiagram_matchingIndex_iff β m).1 cm)
  obtain ⟨Φ, eΦ, hΦ⟩ := h Z hZ
  refine ⟨Z, hZ, Φ, eΦ, fun c ↦ ?_⟩
  let y := diagramExtensionsVertexEquiv _ X (yonedaEquiv (c ≫ Φ))
  refine ⟨y.val, rfl, y.property, ?_⟩
  exact (F.stageExtensionsEval_vertex β X _).symm.trans (by
    rw [Equiv.symm_apply_apply, Category.assoc, hΦ])

end SimplicialObjects

section Nonuniqueness

/-- The additive monoid of natural numbers as a category with one object. -/
private def NatEnd : Type 1 := PUnit

private instance : Unique NatEnd := inferInstanceAs (Unique PUnit)

private instance : SmallCategory NatEnd where
  Hom _ _ := ULift.{1} ℕ
  id _ := ⟨0⟩
  comp f g := ⟨f.down + g.down⟩
  id_comp f := congrArg ULift.up (Nat.zero_add f.down)
  comp_id f := congrArg ULift.up (Nat.add_zero f.down)
  assoc f g h := congrArg ULift.up (Nat.add_assoc f.down g.down h.down)

private def natEndReedy : ReedyCategory NatEnd where
  left := ⊤
  right := MorphismProperty.isomorphisms NatEnd
  factorizationSystem := IsOrthogonalFactorizationSystem.top_isomorphisms
  iso_eqToHom {a b} f h := by
    have eq : f.down + (inv f).down = 0 := congrArg ULift.down (IsIso.hom_inv_id f)
    obtain rfl := Subsingleton.elim a b
    exact ⟨rfl, congrArg ULift.up (Nat.add_eq_zero_iff.mp eq).1⟩
  wellFounded_step := ⟨fun X ↦ ⟨X, fun Y h ↦ ((reedyStep_iff.mp h).1 (Subsingleton.elim Y X)).elim⟩⟩

private def natEndFiltration : GoodFiltration natEndReedy where
  length := 1
  stage := Equiv.ofUnique _ _
  strictMono := by
    intro X Y h
    induction h with
    | single step => exact ((reedyStep_iff.mp step).1 (Subsingleton.elim _ _)).elim
    | tail _ step _ => exact ((reedyStep_iff.mp step).1 (Subsingleton.elim _ _)).elim

private abbrev stageZero : Set.Iio natEndFiltration.length :=
  ⟨0, show (0 : Ordinal) < 1 from zero_lt_one⟩

private theorem not_earlier (X : NatEnd) : ¬ natEndFiltration.earlier stageZero X := by
  intro h
  change (natEndFiltration.stage X).val < 0 at h
  exact not_lt_bot h

/-- The category of sets, with its sets of maps lifted to the universe of its objects. -/
private abbrev Sets : Type 1 := ULiftHom.{1} Type

/-- The set with two elements on which the generator acts by `f`. -/
private def action (f : Bool → Bool) : NatEnd ⥤ Sets where
  obj _ := ULiftHom.objUp Bool
  map n := ⟨↾(f^[n.down])⟩
  map_id _ := rfl
  map_comp m n := by
    apply ULift.ext
    ext x
    change f^[m.down + n.down] x = f^[n.down] (f^[m.down] x)
    rw [Nat.add_comm]
    exact Function.iterate_add_apply f n.down m.down x

/-- The arrow of sets given by an edge of the nerve. -/
private def arrow (e : (nerve Sets) _⦋1⦌) : Arrow Type :=
  Arrow.mk (ULiftHom.down.map (ComposableArrows.hom e))

private theorem no_square {A B D A' B' D' : Type} (f : A ⟶ B) (g : B ⟶ D) (f' : A' ⟶ B')
    (g' : B' ⟶ D') (h₁ : Arrow.mk f = Arrow.mk (↾(id : Bool → Bool)))
    (h₂ : Arrow.mk g = Arrow.mk f') (h₃ : Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g'))
    (h₄ : Arrow.mk g' = Arrow.mk (↾not)) : False := by
  cases h₁
  cases h₄
  cases h₂
  have h := (Arrow.mk_inj _ _).1 h₃
  have h' : f' true = !(f' true) := congrArg (fun k : Bool ⟶ Bool ↦ k true) h
  cases h'' : f' true <;> simp [h''] at h'

/-- A prism over an edge cannot have the identity and the exchange of two elements as its ends. -/
private theorem no_prism {Z : SSet.{1}} (H : (Δ[1] : SSet.{1}) ⊗ Z ⟶ nerve Sets)
    (t : Z _⦋1⦌) (ht : Z.δ 0 t = Z.δ 1 t)
    (h₀ : arrow (((stdSimplex.δ (1 : Fin 2) ▷ Z) ≫ H).app _
      ((Δ[0] : SSet.{1}).σ 0 (yonedaEquiv (𝟙 _)), t)) =
      Arrow.mk (↾(id : Bool → Bool)))
    (h₁ : arrow (((stdSimplex.δ (0 : Fin 2) ▷ Z) ≫ H).app _
      ((Δ[0] : SSet.{1}).σ 0 (yonedaEquiv (𝟙 _)), t)) =
      Arrow.mk (↾not)) : False := by
  let D := (Δ[1] : SSet.{1})
  let ι : D _⦋1⦌ := yonedaEquiv (𝟙 _)
  let s₁ : (D ⊗ Z) _⦋2⦌ := (D.σ 0 ι, Z.σ 1 t)
  let s₂ : (D ⊗ Z) _⦋2⦌ := (D.σ 1 ι, Z.σ 0 t)
  have e₁₁ : (D ⊗ Z).δ 1 s₁ = (ι, t) :=
    Prod.ext (D.δ_comp_σ_succ_apply 0 ι) (Z.δ_comp_σ_self_apply 1 t)
  have e₁₂ : (D ⊗ Z).δ 2 s₁ = (D.σ 0 (D.δ 1 ι), t) :=
    Prod.ext (D.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) ι) (Z.δ_comp_σ_succ_apply 1 t)
  have e₁₀ : (D ⊗ Z).δ 0 s₁ = (ι, Z.σ 0 (Z.δ 0 t)) :=
    Prod.ext (D.δ_comp_σ_self_apply 0 ι) (Z.δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) t)
  have e₂₁ : (D ⊗ Z).δ 1 s₂ = (ι, t) :=
    Prod.ext (D.δ_comp_σ_self_apply 1 ι) (Z.δ_comp_σ_succ_apply 0 t)
  have e₂₂ : (D ⊗ Z).δ 2 s₂ = (ι, Z.σ 0 (Z.δ 1 t)) :=
    Prod.ext (D.δ_comp_σ_succ_apply 1 ι) (Z.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) t)
  have e₂₀ : (D ⊗ Z).δ 0 s₂ = (D.σ 0 (D.δ 0 ι), t) :=
    Prod.ext (D.δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) ι) (Z.δ_comp_σ_self_apply 0 t)
  obtain ⟨A, B, E, f, g, h⟩ := ComposableArrows.mk₂_surjective (H.app _ s₁)
  obtain ⟨A', B', E', f', g', h'⟩ := ComposableArrows.mk₂_surjective (H.app _ s₂)
  have k (s : (D ⊗ Z) _⦋2⦌) (i : Fin 3) : (nerve Sets).δ i (H.app _ s) =
      H.app _ ((D ⊗ Z).δ i s) := (δ_naturality_apply H i s).symm
  refine no_square (ULiftHom.down.map f) (ULiftHom.down.map g) (ULiftHom.down.map f')
    (ULiftHom.down.map g') ?_ ?_ ?_ ?_
  · refine Eq.trans ?_ h₀
    change arrow ((nerve Sets).δ 2 (ComposableArrows.mk₂ f g)) = _
    rw [← h, k, e₁₂]
    rfl
  · change arrow ((nerve Sets).δ 0 (ComposableArrows.mk₂ f g)) =
      arrow ((nerve Sets).δ 2 (ComposableArrows.mk₂ f' g'))
    rw [← h, ← h', k, k, e₁₀, e₂₂, ht]
  · change arrow ((nerve Sets).δ 1 (ComposableArrows.mk₂ f g)) =
      arrow ((nerve Sets).δ 1 (ComposableArrows.mk₂ f' g'))
    rw [← h, ← h', k, k, e₁₁, e₂₁]
  · refine Eq.trans ?_ h₁
    change arrow ((nerve Sets).δ 0 (ComposableArrows.mk₂ f' g')) = _
    rw [← h', k, e₂₀]
    rfl

private abbrev stageAction (f : Bool → Bool) : natEndFiltration.Stage stageZero ⥤ Sets :=
  (natEndFiltration.atStage stageZero).ι ⋙ action f

/-- The empty diagram on the earlier subcategory. -/
private abbrev emptyDiagram : nerve (natEndFiltration.Lower stageZero) ⟶ nerve Sets :=
  nerveMap ((natEndFiltration.earlier stageZero).ι ⋙ action id)

private theorem lower_hom_ext {Z : SSet.{1}} (f g : nerve (natEndFiltration.Lower stageZero) ⟶ Z) :
    f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  exact (not_earlier _ (s.obj 0).property).elim

private theorem join_functor_eq (f g : Bool → Bool) :
    natEndFiltration.stageJoinFunctor stageZero ⋙ stageAction f =
      natEndFiltration.stageJoinFunctor stageZero ⋙ stageAction g := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b k ↦ ?_
  rcases a with (a | a) | a
  · exact (not_earlier _ a.property).elim
  · rcases b with (b | b) | b
    · exact (not_earlier _ b.property).elim
    · rfl
    · exact (not_earlier _ b.property).elim
  · exact (not_earlier _ a.property).elim

private theorem join_eq (f g : Bool → Bool) :
    natEndFiltration.stageJoinMap stageZero ≫ nerveMap (stageAction f) =
      natEndFiltration.stageJoinMap stageZero ≫ nerveMap (stageAction g) := by
  have h := congrArg (fun G ↦ nerveMap G) (join_functor_eq f g)
  simp only [ReedyCategory.GoodFiltration.stageJoinMap, Category.assoc]
  congr 2

private theorem exists_edge_of_map_eq {A B : SSet.{1}} [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} (hf : categoricalEquivalences f) {x y : A _⦋0⦌} (h : f.app _ x = f.app _ y) :
    Nonempty (A.Edge x y) := by
  have := isEquivalence_hoFunctor_map_of_categoricalEquivalences hf
  let k : (mapHomotopyCategory f).obj (.mk x) ⟶ (mapHomotopyCategory f).obj (.mk y) :=
    eqToHom (congrArg HomotopyCategory.mk h)
  obtain ⟨e, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    ((mapHomotopyCategory f).preimage k)
  exact ⟨e⟩

/-- Without the hypothesis on endomorphisms, restriction to the join is not a categorical
equivalence, even for diagrams with values in the category of sets, which has all small limits and
colimits. -/
theorem exists_not_categoricalEquivalences_stageExtensionsRestrict :
    ∃ (J : Type 1) (_ : SmallCategory J) (R : ReedyCategory J) (F : GoodFiltration R)
      (β : Set.Iio F.length) (X : nerve (F.Lower β) ⟶ nerve Sets),
        ¬ categoricalEquivalences (F.stageExtensionsRestrict β X) := by
  refine ⟨NatEnd, inferInstance, natEndReedy, natEndFiltration, stageZero, emptyDiagram, ?_⟩
  intro h
  let F := natEndFiltration
  let β := stageZero
  let e := diagramExtensionsVertexEquiv (nerveMap (F.lowerToStage β)) emptyDiagram
  let x₀ := e.symm ⟨nerveMap (stageAction id), lower_hom_ext _ _⟩
  let x₁ := e.symm ⟨nerveMap (stageAction not), lower_hom_ext _ _⟩
  have hx : (F.stageExtensionsRestrict β emptyDiagram).app _ x₀ =
      (F.stageExtensionsRestrict β emptyDiagram).app _ x₁ := by
    apply (diagramExtensionsVertexEquiv _ _).injective
    apply Subtype.ext
    rw [F.stageExtensionsRestrict_vertex, F.stageExtensionsRestrict_vertex]
    change F.stageJoinMap β ≫ (e x₀).val = F.stageJoinMap β ≫ (e x₁).val
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact join_eq id not
  have := F.quasicategory_stageExtensions β emptyDiagram
  have := F.quasicategory_joinExtensions β (F.lowerJoinMap β ≫ emptyDiagram)
  obtain ⟨k⟩ := exists_edge_of_map_eq h hx
  let H := (diagramExtensionsHomEquiv (nerveMap (F.lowerToStage β)) emptyDiagram Δ[1]
    (yonedaEquiv.symm k.edge)).val
  have hH (i : Fin 2) (x : (F.stageExtensions β emptyDiagram) _⦋0⦌)
      (hi : (F.stageExtensions β emptyDiagram).δ i k.edge = x) :
      (stdSimplex.δ i ▷ nerve (F.Stage β)) ≫ H = snd _ _ ≫ (e x).val := by
    rw [← diagramExtensionsHomEquiv_naturality, ← diagramExtensionsHomEquiv_vertex, ← hi]
    congr 2
    exact stdSimplex.δ_comp_yonedaEquiv_symm _ _
  let s : F.stageStar β ⟶ F.stageStar β := ObjectProperty.homMk (ULift.up 1)
  let t : (nerve (F.Stage β)) _⦋1⦌ := ComposableArrows.mk₁ s
  refine no_prism H t (nerveEquiv.injective rfl) ?_ ?_
  · rw [hH 1 x₀ k.src_eq, Equiv.apply_symm_apply]
    rfl
  · rw [hH 0 x₁ k.tgt_eq, Equiv.apply_symm_apply]
    rfl

end Nonuniqueness

section Nonexistence

private instance : SmallCategory Obj where
  Hom := Arr
  id
    | .a => .idA
    | .j => .idJ
  comp := Arr.comp
  id_comp k := by cases k <;> rfl
  comp_id k := by cases k <;> rfl
  assoc k l m := by cases k <;> cases l <;> cases m <;> rfl

private theorem lifts {x y z w : Obj} (i : Arr x y) (p : Arr z w) (hi : IsLeft i)
    (hp : IsRight p) : @HasUniqueLiftingProperty Obj _ x y z w i p := by
  refine hasUniqueLiftingProperty_iff.mpr fun {u v} sq ↦ ?_
  have h : Arr.comp u p = Arr.comp i v := sq.w
  change Arr x z at u
  change Arr y w at v
  change ∃! d : Arr y z, Arr.comp i d = u ∧ Arr.comp d p = v
  cases i <;> cases p <;>
    try first | (exact False.elim hi) | (exact False.elim hp)
  all_goals cases u <;> cases v <;> first
    | (cases h; done)
    | (exact ⟨.idA, ⟨rfl, rfl⟩, fun d _ ↦ by cases d; rfl⟩)
    | (refine ⟨.idJ, ⟨rfl, rfl⟩, fun d hd ↦ ?_⟩
       cases d <;> first
         | rfl
         | (have hd' := hd.1; cases hd'; done)
         | (have hd' := hd.2; cases hd'))
    | (refine ⟨.g, ⟨rfl, rfl⟩, fun d hd ↦ ?_⟩
       cases d <;> first
         | rfl
         | (have hd' := hd.1; cases hd'; done)
         | (have hd' := hd.2; cases hd'))
    | (refine ⟨.f₀, ⟨rfl, rfl⟩, fun d hd ↦ ?_⟩
       cases d <;> first
         | rfl
         | (have hd' := hd.1; cases hd'))
    | (refine ⟨.f₁, ⟨rfl, rfl⟩, fun d hd ↦ ?_⟩
       cases d <;> first
         | rfl
         | (have hd' := hd.1; cases hd'))

private def objReedy : ReedyCategory Obj where
  left _ _ k := IsLeft k
  right _ _ k := IsRight k
  factorizationSystem := by
    refine ⟨⟨fun {x y} k ↦ ?_⟩, fun {x y} i ↦ ⟨fun hi _ _ p hp ↦ lifts i p hi hp, fun h ↦ ?_⟩,
      fun {x y} p ↦ ⟨fun hp _ _ i hi ↦ lifts i p hi hp, fun h ↦ ?_⟩⟩
    · change Arr x y at k
      cases k
      · exact ⟨_, Arr.idA, Arr.idA, rfl, trivial, trivial⟩
      · exact ⟨_, Arr.idA, Arr.f₀, rfl, trivial, trivial⟩
      · exact ⟨_, Arr.idA, Arr.f₁, rfl, trivial, trivial⟩
      · exact ⟨_, Arr.idJ, Arr.idJ, rfl, trivial, trivial⟩
      · exact ⟨_, Arr.g, Arr.idJ, rfl, trivial, trivial⟩
    · change Arr x y at i
      cases i
      · trivial
      · obtain ⟨d, -, -⟩ := hasUniqueLiftingProperty_iff.mp (h (X := .a) (Y := .j) Arr.f₀ trivial)
          (f := Arr.idA) (g := Arr.idJ) ⟨rfl⟩
        exact (nomatch (show Arr .j .a from d))
      · obtain ⟨d, -, -⟩ := hasUniqueLiftingProperty_iff.mp (h (X := .a) (Y := .j) Arr.f₁ trivial)
          (f := Arr.idA) (g := Arr.idJ) ⟨rfl⟩
        exact (nomatch (show Arr .j .a from d))
      · trivial
      · trivial
    · change Arr x y at p
      cases p
      · trivial
      · trivial
      · trivial
      · trivial
      · obtain ⟨d, hd, -⟩ := hasUniqueLiftingProperty_iff.mp (h (A := .j) (B := .j) Arr.g trivial)
          (f := Arr.idJ) (g := Arr.idJ) ⟨rfl⟩
        change Arr .j .j at d
        have hd' : Arr.comp Arr.g d = Arr.idJ := hd.1
        cases d <;> cases hd'
  iso_eqToHom {x y} k hk := by
    obtain ⟨l, h, -⟩ := hk
    change Arr x y at k
    change Arr y x at l
    change Arr.comp k l = 𝟙 x at h
    cases k with
    | idA => exact ⟨rfl, rfl⟩
    | f₀ => exact (nomatch l)
    | f₁ => exact (nomatch l)
    | idJ => exact ⟨rfl, rfl⟩
    | g =>
      change Arr.comp Arr.g l = Arr.idJ at h
      cases l <;> exact (nomatch h)
  wellFounded_step := by
    have ha : Acc (reedyStep (fun _ _ k ↦ IsLeft k) (fun _ _ k ↦ IsRight k)) Obj.a := by
      refine ⟨_, fun y h ↦ ?_⟩
      cases y with
      | a => exact ((reedyStep_iff.1 h).1 rfl).elim
      | j =>
        obtain ⟨-, ⟨k, -⟩ | ⟨k, hk⟩⟩ := reedyStep_iff.1 h
        · exact (nomatch (show Arr .j .a from k))
        · change Arr .a .j at k
          cases k <;> (exact False.elim hk)
    refine ⟨fun x ↦ ?_⟩
    cases x with
    | a => exact ha
    | j =>
      refine ⟨_, fun y h ↦ ?_⟩
      cases y with
      | a => exact ha
      | j => exact ((reedyStep_iff.1 h).1 rfl).elim

private theorem eq_of_step {x y : Obj} (h : reedyStep objReedy.left objReedy.right x y) :
    x = .a ∧ y = .j := by
  obtain ⟨hne, ⟨k, -⟩ | ⟨k, hk⟩⟩ := reedyStep_iff.1 h
  · change Arr x y at k
    cases k <;> first | (exact ⟨rfl, rfl⟩) | (exact (hne rfl).elim)
  · change Arr y x at k
    cases k <;> first | (exact False.elim hk) | (exact (hne rfl).elim)

private theorem objStage_bijective : Function.Bijective objStage := by
  constructor
  · intro x y h
    have h' := congrArg Subtype.val h
    cases x <;> cases y <;> first
      | rfl
      | (exact ((zero_ne_one : (0 : Ordinal.{1}) ≠ 1) h').elim)
      | (exact ((one_ne_zero : (1 : Ordinal.{1}) ≠ 0) h').elim)
  · rintro ⟨o, ho⟩
    have ho' : o ≤ 1 := Order.lt_succ_iff.1 (by simpa [← one_add_one_eq_two] using ho)
    rcases ho'.lt_or_eq with h | rfl
    · obtain rfl := Order.lt_one_iff.1 h
      exact ⟨.a, rfl⟩
    · exact ⟨.j, rfl⟩

private def objFiltration : GoodFiltration objReedy where
  length := 2
  stage := Equiv.ofBijective objStage objStage_bijective
  strictMono x y h := by
    have : x = .a ∧ y = .j := by
      induction h with
      | single h => exact eq_of_step h
      | tail _ h ih => exact ⟨ih.1, (eq_of_step h).2⟩
    obtain ⟨rfl, rfl⟩ := this
    exact (zero_lt_one : (0 : Ordinal.{1}) < 1)

private abbrev stageOne : Set.Iio objFiltration.length :=
  ⟨1, show (1 : Ordinal.{1}) < 2 from one_lt_two⟩

private theorem adjoined_stageOne : objFiltration.adjoined stageOne = .j :=
  objFiltration.stage.symm_apply_eq.2 rfl

private theorem eq_a_of_earlier {x : Obj} (h : objFiltration.earlier stageOne x) : x = .a := by
  cases x with
  | a => rfl
  | j => exact (lt_irrefl (1 : Ordinal.{1}) h).elim

private instance : IsEmpty (objFiltration.Outgoing stageOne) := by
  refine ⟨fun A ↦ ?_⟩
  have h : ∀ x y : Obj, x = .j → y = .a → Arr x y → False := by
    rintro _ _ rfl rfl k
    exact (nomatch k)
  exact h _ _ adjoined_stageOne (eq_a_of_earlier A.property) A.obj.hom

private theorem value_comp {x y z : Obj} (k : Arr x y) (l : Arr y z) (hx : x = .a) (hy : y = .a) :
    value (Arr.comp k l) = value l := by
  subst hx hy
  cases k
  rfl

/-- The set with two elements. -/
private abbrev boolSet : Sets := ULiftHom.objUp Bool

private def boolMap (f : Bool → Bool) : boolSet ⟶ boolSet := ULift.up (↾f)

/-- The diagram on the category of earlier objects over `j`, followed by the point `j`. Its value
is the set with two elements. -/
private def coneFunctor : Join (objFiltration.Incoming stageOne) GoodFiltration.Star.{1} ⥤ Sets :=
  Join.mkFunctor ((Functor.const _).obj boolSet)
    ((Functor.const _).obj boolSet)
    { app X := boolMap (value X.1.obj.hom)
      naturality X Y k := by
        have h : value X.1.obj.hom = value Y.1.obj.hom := by
          rw [← value_comp k.1.hom.left Y.1.obj.hom (eq_a_of_earlier X.1.property)
            (eq_a_of_earlier Y.1.property)]
          exact congrArg value (Over.w k.1.hom).symm
        apply ULift.ext
        ext b
        exact (congrFun h b).symm }

private def coneJoinFunctor :
    Join (Join (objFiltration.Incoming stageOne) GoodFiltration.Star.{1})
      (objFiltration.Outgoing stageOne) ⥤ Sets :=
  Join.mkFunctor coneFunctor ((Functor.const _).obj boolSet)
    { app X := isEmptyElim X.2
      naturality X := isEmptyElim X.2 }

/-- The constant diagram on the earlier subcategory. -/
private abbrev constantDiagram : objFiltration.Lower stageOne ⥤ Sets :=
  (Functor.const _).obj boolSet

private theorem insertStar_coneJoinFunctor :
    objFiltration.insertStar stageOne ⋙ coneJoinFunctor =
      objFiltration.lowerJoinFunctor stageOne ⋙ constantDiagram := by
  refine CategoryTheory.Functor.ext (fun X ↦ ?_) fun X Y k ↦ ?_
  · cases X with
    | left X => rfl
    | right X => exact (IsEmpty.false X).elim
  · induction k using Join.homInduction with
    | left X Y k => rfl
    | right X Y k => exact (IsEmpty.false X).elim
    | edge X Y => exact (IsEmpty.false Y).elim

private theorem no_factorization {A B D : Sets} (p : A ⟶ B) (e : B ⟶ D)
    (h₀ : Arrow.mk p = Arrow.mk (boolMap fun _ ↦ false))
    (h₁ : Arrow.mk (p ≫ e) = Arrow.mk (boolMap id)) : False := by
  cases h₀
  obtain rfl : D = boolSet := congrArg Comma.right h₁
  have h := (Arrow.mk_inj _ _).1 h₁
  have v (b : Bool) : e.down false = b :=
    congrArg (fun k : boolSet ⟶ boolSet ↦ k.down b) h
  exact Bool.false_ne_true ((v false).symm.trans (v true))

/-- No functor on the enlarged stage induces the given diagram on the join. -/
private theorem stageJoinFunctor_comp_ne (Y : objFiltration.Stage stageOne ⥤ Sets) :
    objFiltration.stageJoinFunctor stageOne ⋙ Y ≠ coneJoinFunctor := by
  intro h
  let F := objFiltration
  have key : ∀ z : Obj, z = .j → ∃ (p q : Arr .a z) (e : Arr z z), Arr.comp p e = q ∧
      value p = (fun _ ↦ false) ∧ value q = id := by
    rintro _ rfl
    exact ⟨.f₀, .f₁, .g, rfl, rfl, rfl⟩
  obtain ⟨p, q, e, hpq, hp, hq⟩ := key _ adjoined_stageOne
  have ha : F.earlier stageOne .a := (zero_lt_one : (0 : Ordinal.{1}) < 1)
  let s : F.Stage stageOne := ⟨.a, le_of_lt ha⟩
  let p' : s ⟶ F.stageStar stageOne := ObjectProperty.homMk p
  let q' : s ⟶ F.stageStar stageOne := ObjectProperty.homMk q
  let e' : F.stageStar stageOne ⟶ F.stageStar stageOne := ObjectProperty.homMk e
  have hc : p' ≫ e' = q' := ObjectProperty.hom_ext _ hpq
  have hY (k : Arr .a (F.adjoined stageOne)) :
      Arrow.mk (Y.map (ObjectProperty.homMk k : s ⟶ F.stageStar stageOne)) =
        Arrow.mk (boolMap (value k)) := by
    let X : F.Incoming stageOne := ⟨Over.mk (show Obj.a ⟶ F.adjoined stageOne from k), ha⟩
    let t := (Join.inclLeft _ (F.Outgoing stageOne)).map
      (Join.edge X (ULift.up 0 : GoodFiltration.Star.{1}))
    exact congrArg (fun G : _ ⥤ Sets ↦ Arrow.mk (G.map t)) h
  have h₀ := hY p
  have h₁ := hY q
  rw [hp] at h₀
  rw [hq] at h₁
  change Arrow.mk (Y.map q') = _ at h₁
  rw [← hc, Y.map_comp] at h₁
  exact no_factorization (Y.map p') (Y.map e') h₀ h₁

private theorem nerveMap_comp {A B D : Type 1} [SmallCategory A] [SmallCategory B]
    [SmallCategory D] (f : A ⥤ B) (g : B ⥤ D) : nerveMap (f ⋙ g) = nerveMap f ≫ nerveMap g :=
  rfl

section JoinComparison

variable {J : Type 1} [SmallCategory J] {R : ReedyCategory J} (F : GoodFiltration R)
  (β : Set.Iio F.length)

/-- The join of simplicial sets with a point in the middle is the nerve of the join of
categories. -/
private def joinComparison :
    F.joinWithStar β ≅
      nerve (Join (Join (F.Incoming β) GoodFiltration.Star.{1}) (F.Outgoing β)) :=
  simplicialJoinBifunctor.mapIso (Iso.prod
    (simplicialJoinBifunctor.mapIso (Iso.prod (Iso.refl (F.incomingNerve β))
      (SSet.stdSimplex.isoNerve.{1} 0)) ≪≫ (nerveJoinIso _ _).symm)
    (Iso.refl (F.outgoingNerve β))) ≪≫ (nerveJoinIso _ _).symm

private theorem stageJoinMap_eq :
    F.stageJoinMap β = (joinComparison F β).hom ≫ nerveMap (F.stageJoinFunctor β) := by
  rw [joinComparison, Iso.trans_hom, Category.assoc]
  rfl

private theorem insertSimplicialStar_joinComparison :
    F.insertSimplicialStar β ≫ (joinComparison F β).hom =
      (nerveJoinIso (F.Incoming β) (F.Outgoing β)).inv ≫ nerveMap (F.insertStar β) := by
  have h : simplicialJoinInl (F.incomingNerve β) (Δ[0] : SSet.{1}) ≫
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ (SSet.stdSimplex.isoNerve.{1} 0).hom) ≫
        (nerveJoinIso _ _).inv =
          nerveMap (Join.inclLeft (F.Incoming β) GoodFiltration.Star.{1}) := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
    exact LeanFormalizations.Quasicategories.nerveJoinIso_inl _ _
  have n : nerveMap (F.insertStar β) ≫ (nerveJoinIso _ _).hom =
      (nerveJoinIso _ _).hom ≫ simplicialJoinBifunctor.map
        (nerveMap (Join.inclLeft (F.Incoming β) GoodFiltration.Star.{1}) ×ₘ
          nerveMap (𝟭 (F.Outgoing β))) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_naturality _ _
  rw [Iso.eq_inv_comp, ← cancel_mono (nerveJoinIso _ _).hom, n, Category.assoc, Category.assoc]
  congr 1
  rw [joinComparison, Iso.trans_hom, Category.assoc, Iso.symm_hom, Iso.inv_hom_id,
    Category.comp_id, GoodFiltration.insertSimplicialStar]
  change simplicialJoinBifunctor.map _ ≫ simplicialJoinBifunctor.map _ = _
  rw [← Functor.map_comp]
  refine congrArg simplicialJoinBifunctor.map (Prod.ext h (Category.comp_id _))

end JoinComparison

/-- Without the hypothesis on endomorphisms, a diagram of sets over the join that extends the
restriction of `X` need not be the restriction of an extension of `X` to the stage, and need not
even be equivalent to one. -/
theorem exists_not_mem_range_stageExtensionsRestrict :
    ∃ (J : Type 1) (_ : SmallCategory J) (R : ReedyCategory J) (F : GoodFiltration R)
      (β : Set.Iio F.length) (X : nerve (F.Lower β) ⟶ nerve Sets)
      (y : (diagramExtensions (F.insertSimplicialStar β) (F.lowerJoinMap β ≫ X)) _⦋0⦌),
        (∀ x : (F.stageExtensions β X) _⦋0⦌, (F.stageExtensionsRestrict β X).app _ x ≠ y) ∧
          ∀ (x : (F.stageExtensions β X) _⦋0⦌)
            (e : Edge ((F.stageExtensionsRestrict β X).app _ x) y), IsEmpty e.InvStruct := by
  let F := objFiltration
  let β := stageOne
  let X := nerveMap constantDiagram
  have hy : F.insertSimplicialStar β ≫ (joinComparison F β).hom ≫ nerveMap coneJoinFunctor =
      F.lowerJoinMap β ≫ X := by
    rw [← Category.assoc, insertSimplicialStar_joinComparison, Category.assoc, ← nerveMap_comp,
      insertStar_coneJoinFunctor, nerveMap_comp, ← Category.assoc]
    rfl
  let v := diagramExtensionsVertexEquiv (F.insertSimplicialStar β) (F.lowerJoinMap β ≫ X)
  suffices key : ∀ x, (F.stageExtensionsRestrict β X).app _ x ≠ v.symm ⟨_, hy⟩ by
    refine ⟨Obj, inferInstance, objReedy, F, β, X, v.symm ⟨_, hy⟩, key, fun x e ↦ ⟨fun he ↦ ?_⟩⟩
    obtain ⟨x', hx'⟩ := F.exists_stageExtensionsRestrict_eq_of_invStruct β X x e ⟨he⟩
    exact key x' hx'
  intro x' hx'
  have h := (F.stageExtensionsRestrict_vertex β X x').symm.trans
    (congrArg (fun z ↦ (v z).val) hx')
  rw [Equiv.apply_symm_apply, stageJoinMap_eq, Category.assoc, Iso.cancel_iso_hom_left] at h
  obtain ⟨Y, hY⟩ := nerveFunctor.map_surjective
    (X := Cat.of (F.Stage β)) (Y := Cat.of Sets) (diagramExtensionsVertexEquiv _ X x').val
  refine stageJoinFunctor_comp_ne Y.toFunctor ?_
  have h' : nerveFunctor.map ((F.stageJoinFunctor β ⋙ Y.toFunctor).toCatHom) =
      nerveFunctor.map coneJoinFunctor.toCatHom := by
    refine Eq.trans ?_ h
    rw [← hY]
    rfl
  exact congrArg Cat.Hom.toFunctor (nerveFunctor.map_injective h')

end Nonexistence

end

end HigherToposTheory.Examples.ReedyInfinityStageExtension
