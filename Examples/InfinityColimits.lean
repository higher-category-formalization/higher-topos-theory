import HigherToposTheory.Chapter4.InfinityColimitComparison

/-!
Examples for limits and colimits in ∞-categories, HTT §1.2.13: Definition
1.2.13.4, Remarks 1.2.13.5 and 1.2.13.7, and Proposition 1.2.13.8.

The main examples are in the nerve of a preorder. There a cocone is a colimit exactly
when its apex lies below the apex of every other cocone, so the coproduct of two propositions
is their disjunction. The helper lemmas describe the vertices and edges of a join and the maps
from a join into the nerve of a preorder.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace InfinityColimitsTests

noncomputable section

/-! ## Vertices and edges of a join -/

section JoinStructure

private theorem augmented_mem_range_id (Y : SSet.{0}) (a : AugmentedSimplexCategoryᵒᵖ)
    (z : (LeanFormalizations.Quasicategories.terminalAugmentation.obj Y).obj a) :
    z ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map (𝟙 Y)).app a) :=
  ⟨z, by rw [CategoryTheory.Functor.map_id]; rfl⟩

private theorem augmented_mem_range_star {X X' : SSet.{0}} (f : X ⟶ X')
    {a : AugmentedSimplexCategoryᵒᵖ} (ha : a = op WithInitial.star)
    (z : (LeanFormalizations.Quasicategories.terminalAugmentation.obj X').obj a) :
    z ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map f).app a) := by
  subst ha
  exact ⟨PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩

private theorem augmented_mem_range_vertex {X : SSet.{0}}
    {a : AugmentedSimplexCategoryᵒᵖ} (ha : a = op (WithInitial.of ⦋0⦌))
    (z : (LeanFormalizations.Quasicategories.terminalAugmentation.obj X).obj a) :
    ∃ x : X _⦋0⦌, z ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map
      (SSet.yonedaEquiv.symm x : (Δ[0] : SSet.{0}) ⟶ X)).app a) := by
  subst ha
  exact ⟨z, SSet.yonedaEquiv (𝟙 _), SSet.yonedaEquiv_symm_app_id (n := 0) z⟩

variable (K Y : SSet.{0})

/-- Every vertex of a join comes from one of its two factors (`simplicialJoin_vertex_mem_range`). -/
theorem join_vertex_cases (z : (simplicialJoin K Y) _⦋0⦌) :
    (∃ k, (simplicialJoinInl K Y).app (op ⦋0⦌) k = z) ∨
      ∃ y, (simplicialJoinInr K Y).app (op ⦋0⦌) y = z :=
  simplicialJoin_vertex_mem_range K Y z

/-- An edge of a join comes from one of its factors or lies in the join of two vertices. -/
theorem join_edge_cases (e : (simplicialJoin K Y) _⦋1⦌) :
    (∃ e', (simplicialJoinInl K Y).app (op ⦋1⦌) e' = e) ∨
      (∃ e', (simplicialJoinInr K Y).app (op ⦋1⦌) e' = e) ∨
        ∃ (k : K _⦋0⦌) (y : Y _⦋0⦌) (e' : (simplicialJoin (Δ[0] : SSet.{0}) Δ[0]) _⦋1⦌),
          (simplicialJoinBifunctor.map
            (SSet.yonedaEquiv.symm k ×ₘ SSet.yonedaEquiv.symm y)).app (op ⦋1⦌) e' = e := by
  obtain ⟨⟨c, w⟩, rfl⟩ :=
    (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K Y (op ⦋1⦌)).surjective e
  let E := ⊥_ SSet.{0}
  fin_cases c
  · right; left
    obtain ⟨a, ha⟩ := (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff
      (initial.to K) (𝟙 Y) (op ⦋1⦌) 0 w).2
      ⟨augmented_mem_range_star _
          ((congrArg Prod.fst (LeanFormalizations.Quasicategories.joinCutObject_left _ _)).trans
            rfl) w.1,
        augmented_mem_range_id Y _ w.2⟩
    let : IsIso (simplicialJoinInr E Y) :=
      LeanFormalizations.Quasicategories.isIso_simplicialJoinInr_initial Y
    refine ⟨(inv (simplicialJoinInr E Y)).app (op ⦋1⦌) a, ?_⟩
    have h := simplicialJoinInr_naturality (initial.to K) (𝟙 Y)
    rw [Category.id_comp] at h
    have h' : inv (simplicialJoinInr E Y) ≫ simplicialJoinInr K Y =
        simplicialJoinBifunctor.map (initial.to K ×ₘ 𝟙 Y) := by
      rw [← h, IsIso.inv_hom_id_assoc]
    exact (ConcreteCategory.congr_hom (congr_app h' (op ⦋1⦌)) a).trans ha
  · right; right
    obtain ⟨k, hk⟩ := augmented_mem_range_vertex
      ((congrArg Prod.fst (LeanFormalizations.Quasicategories.joinCutObject_left _ _)).trans
        rfl) w.1
    obtain ⟨y, hy⟩ := augmented_mem_range_vertex
      ((congrArg Prod.snd (LeanFormalizations.Quasicategories.joinCutObject_left _ _)).trans
        rfl) w.2
    obtain ⟨a, ha⟩ := (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff
      _ _ (op ⦋1⦌) 1 w).2 ⟨hk, hy⟩
    exact ⟨k, y, a, ha⟩
  · left
    obtain ⟨a, ha⟩ := (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff
      (𝟙 K) (initial.to Y) (op ⦋1⦌) 2 w).2
      ⟨augmented_mem_range_id K _ w.1,
        augmented_mem_range_star _
          ((congrArg Prod.snd (LeanFormalizations.Quasicategories.joinCutObject_left _ _)).trans
            rfl) w.2⟩
    let : IsIso (simplicialJoinInl K E) :=
      LeanFormalizations.Quasicategories.isIso_simplicialJoinInl_initial K
    refine ⟨(inv (simplicialJoinInl K E)).app (op ⦋1⦌) a, ?_⟩
    have h := simplicialJoinInl_naturality (𝟙 K) (initial.to Y)
    rw [Category.id_comp] at h
    have h' : inv (simplicialJoinInl K E) ≫ simplicialJoinInl K Y =
        simplicialJoinBifunctor.map (𝟙 K ×ₘ initial.to Y) := by
      rw [← h, IsIso.inv_hom_id_assoc]
    exact (ConcreteCategory.congr_hom (congr_app h' (op ⦋1⦌)) a).trans ha

/-- The inclusion of the left factor of a join is a monomorphism. -/
instance : Mono (simplicialJoinInl K Y) := by
  let E := ⊥_ SSet.{0}
  let : IsIso (simplicialJoinInl K E) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInl_initial K
  let : Mono (initial.to Y) := inferInstanceAs (Mono (initial.to Y))
  let : Mono (simplicialJoinBifunctor.map (𝟙 K ×ₘ initial.to Y)) :=
    LeanFormalizations.Quasicategories.simplicialJoin_map_mono _ _
  have h := simplicialJoinInl_naturality (𝟙 K) (initial.to Y)
  rw [Category.id_comp] at h
  rw [← h]
  infer_instance

/-- The inclusion of the right factor of a join is a monomorphism. -/
instance : Mono (simplicialJoinInr K Y) := by
  let E := ⊥_ SSet.{0}
  let : IsIso (simplicialJoinInr E Y) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInr_initial Y
  let : Mono (initial.to K) := inferInstanceAs (Mono (initial.to K))
  let : Mono (simplicialJoinBifunctor.map (initial.to K ×ₘ 𝟙 Y)) :=
    LeanFormalizations.Quasicategories.simplicialJoin_map_mono _ _
  have h := simplicialJoinInr_naturality (initial.to K) (𝟙 Y)
  rw [Category.id_comp] at h
  rw [← h]
  infer_instance

theorem app_injective_of_mono {X Z : SSet.{0}} (f : X ⟶ Z) [Mono f] (d : SimplexCategoryᵒᵖ) :
    Function.Injective (f.app d) :=
  (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app f).1 inferInstance d)

/-- Collapsing each factor of a join to a point gives a map to `Δ[1]`. -/
def joinCollapse : simplicialJoin K Y ⟶ Δ[1] :=
  simplicialJoinBifunctor.map
      (stdSimplex.isTerminalObj₀.from K ×ₘ stdSimplex.isTerminalObj₀.from Y) ≫
    (simplicialJoinStdIso 0 0).hom

theorem joinCollapse_inl_app (k : K _⦋0⦌) :
    (joinCollapse K Y).app _ ((simplicialJoinInl K Y).app _ k) = stdSimplex.obj₀Equiv.symm 0 := by
  have h : simplicialJoinInl K Y ≫ joinCollapse K Y = stdSimplex.isTerminalObj₀.from K ≫
      stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) := by
    rw [joinCollapse, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      simplicialJoinStdIso_inl]
  refine (ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) k).trans ?_
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

theorem joinCollapse_inr_app (y : Y _⦋0⦌) :
    (joinCollapse K Y).app _ ((simplicialJoinInr K Y).app _ y) = stdSimplex.obj₀Equiv.symm 1 := by
  have h : simplicialJoinInr K Y ≫ joinCollapse K Y = stdSimplex.isTerminalObj₀.from Y ≫
      stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) := by
    rw [joinCollapse, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      simplicialJoinStdIso_inr]
  refine (ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) y).trans ?_
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- No vertex of a join lies in both factors. -/
theorem join_inl_ne_inr (k : K _⦋0⦌) (y : Y _⦋0⦌) :
    (simplicialJoinInl K Y).app _ k ≠ (simplicialJoinInr K Y).app _ y := by
  intro h
  have h' := congrArg ((joinCollapse K Y).app _) h
  rw [joinCollapse_inl_app, joinCollapse_inr_app] at h'
  exact absurd (stdSimplex.obj₀Equiv.symm.injective h') (by decide)

theorem stdSimplexOne_edge (ε : (Δ[1] : SSet.{0}) _⦋1⦌) :
    (Δ[1] : SSet.{0}).δ 1 ε = (Δ[1] : SSet.{0}).δ 0 ε ∨
      ((Δ[1] : SSet.{0}).δ 1 ε = stdSimplex.obj₀Equiv.symm 0 ∧
        (Δ[1] : SSet.{0}).δ 0 ε = stdSimplex.obj₀Equiv.symm 1) := by
  have hm := stdSimplex.monotone_apply ε (show (0 : Fin 2) ≤ 1 by decide)
  have h1 : stdSimplex.obj₀Equiv ((Δ[1] : SSet.{0}).δ 1 ε) = stdSimplex.asOrderHom ε 0 := rfl
  have h0 : stdSimplex.obj₀Equiv ((Δ[1] : SSet.{0}).δ 0 ε) = stdSimplex.asOrderHom ε 1 := rfl
  rw [← stdSimplex.obj₀Equiv.apply_eq_iff_eq, ← stdSimplex.obj₀Equiv.apply_eq_iff_eq,
    ← stdSimplex.obj₀Equiv.apply_eq_iff_eq, h1, h0, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change stdSimplex.asOrderHom ε 0 ≤ stdSimplex.asOrderHom ε 1 at hm
  generalize stdSimplex.asOrderHom ε 0 = a at hm ⊢
  generalize stdSimplex.asOrderHom ε 1 = b at hm ⊢
  fin_cases a <;> fin_cases b <;> simp_all

/-- The vertex of `Δ[0]`. -/
abbrev pt : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)

theorem iso_app_injective {X Z : SSet.{0}} (e : X ≅ Z) (d : SimplexCategoryᵒᵖ) :
    Function.Injective (e.hom.app d) := by
  intro a b h
  have h' := congrArg (e.inv.app d) h
  change (e.hom ≫ e.inv).app d a = (e.hom ≫ e.inv).app d b at h'
  rwa [e.hom_inv_id] at h'

/-- An edge of `Δ⁰ ⋆ Δ⁰` is degenerate or goes from the left point to the right point. -/
theorem pointJoin_edge (e : (simplicialJoin (Δ[0] : SSet.{0}) Δ[0]) _⦋1⦌) :
    (simplicialJoin (Δ[0] : SSet.{0}) Δ[0]).δ 1 e = (simplicialJoin (Δ[0] : SSet.{0}) Δ[0]).δ 0 e ∨
      ((simplicialJoin (Δ[0] : SSet.{0}) Δ[0]).δ 1 e =
          (simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0]).app _ pt ∧
        (simplicialJoin (Δ[0] : SSet.{0}) Δ[0]).δ 0 e =
          (simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0]).app _ pt) := by
  let ι := simplicialJoinStdIso.{0} 0 0
  have hδ (i : Fin 2) : ι.hom.app _ ((simplicialJoin (Δ[0] : SSet.{0}) Δ[0]).δ i e) =
      (Δ[1] : SSet.{0}).δ i (ι.hom.app _ e) :=
    ConcreteCategory.congr_hom (ι.hom.naturality (SimplexCategory.δ i).op) e
  have hl : ι.hom.app _ ((simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0]).app _ pt) =
      stdSimplex.obj₀Equiv.symm 0 := by
    refine (ConcreteCategory.congr_hom (congr_app (simplicialJoinStdIso_inl.{0} 0 0) (op ⦋0⦌))
      pt).trans ?_
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  have hr : ι.hom.app _ ((simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0]).app _ pt) =
      stdSimplex.obj₀Equiv.symm 1 := by
    refine (ConcreteCategory.congr_hom (congr_app (simplicialJoinStdIso_inr.{0} 0 0) (op ⦋0⦌))
      pt).trans ?_
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rcases stdSimplexOne_edge (ι.hom.app _ e) with h | ⟨h₁, h₀⟩
  · left
    apply iso_app_injective ι
    rw [hδ, hδ, h]
  · right
    refine ⟨iso_app_injective ι _ ?_, iso_app_injective ι _ ?_⟩
    · rw [hδ, h₁, hl]
    · rw [hδ, h₀, hr]

end JoinStructure

/-! ## Maps into the nerve of a preorder -/

section PosetNerve

variable {P : Type} [Preorder P]

/-- The element of `P` named by a vertex of its nerve. -/
abbrev vertexValue (z : (nerve P) _⦋0⦌) : P := z.obj 0

/-- The vertex at position `i` of a simplex. -/
abbrev vertexAt {X : SSet.{0}} {d : SimplexCategory} (x : X.obj (op d)) (i : Fin (d.len + 1)) :
    X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ d i).op x

theorem nerve_app_obj {X : SSet.{0}} (f : X ⟶ nerve P) {d : SimplexCategory}
    (x : X.obj (op d)) (i : Fin (d.len + 1)) :
    (f.app (op d) x).obj i = vertexValue (f.app (op ⦋0⦌) (vertexAt x i)) := by
  have h := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ d i).op) x
  change f.app _ (vertexAt x i) = (nerve P).map (SimplexCategory.const ⦋0⦌ d i).op
    (f.app _ x) at h
  rw [h]
  rfl

/-- Maps into the nerve of a preorder are determined by their values on vertices. -/
theorem nerve_hom_ext {X : SSet.{0}} {f g : X ⟶ nerve P}
    (h : ∀ x : X _⦋0⦌, vertexValue (f.app _ x) = vertexValue (g.app _ x)) : f = g := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply CategoryTheory.nerve.ext_of_isThin
  funext i
  rw [nerve_app_obj f, nerve_app_obj g, h]

/-- A map into the nerve of a preorder is monotone along every edge. -/
theorem vertexValue_le_of_edge {X : SSet.{0}} (f : X ⟶ nerve P) (e : X _⦋1⦌) :
    vertexValue (f.app _ (X.δ 1 e)) ≤ vertexValue (f.app _ (X.δ 0 e)) := by
  have h1 := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (1 : Fin 2)).op) e
  have h0 := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (0 : Fin 2)).op) e
  change f.app _ (X.δ 1 e) = (nerve P).δ 1 (f.app _ e) at h1
  change f.app _ (X.δ 0 e) = (nerve P).δ 0 (f.app _ e) at h0
  rw [h1, h0]
  exact leOfHom ((f.app _ e).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))

private theorem const_zero_eq_id : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by
  ext a
  fin_cases a
  rfl

private theorem vertexAt_zero {X : SSet.{0}} (z : X _⦋0⦌) : vertexAt (d := ⦋0⦌) z 0 = z := by
  rw [vertexAt, const_zero_eq_id, op_id, Functor.map_id_apply]

private theorem δ_mkOfLe {n : ℕ} (i j : Fin (n + 1)) (h : i ≤ j) (a : Fin 2) :
    SimplexCategory.δ a ≫ SimplexCategory.mkOfLe i j h =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ (if a = 0 then j else i) := by
  ext x
  fin_cases x
  fin_cases a <;> rfl

/-- A map into the nerve of a preorder from a vertex function that is monotone along every
edge. -/
def nerveOfMonotone (X : SSet.{0}) (v : X _⦋0⦌ → P)
    (hv : ∀ e : X _⦋1⦌, v (X.δ 1 e) ≤ v (X.δ 0 e)) : X ⟶ nerve P where
  app d := TypeCat.ofHom fun x ↦ Monotone.functor (f := fun i ↦ v (vertexAt (d := d.unop) x i))
    (by
      intro i j hij
      have h := hv (X.map (SimplexCategory.mkOfLe i j hij).op x)
      have h₁ : X.δ 1 (X.map (SimplexCategory.mkOfLe i j hij).op x) = vertexAt x i := by
        change X.map (SimplexCategory.δ 1).op (X.map (SimplexCategory.mkOfLe i j hij).op x) = _
        rw [← Functor.map_comp_apply, ← op_comp, δ_mkOfLe]
        rfl
      have h₀ : X.δ 0 (X.map (SimplexCategory.mkOfLe i j hij).op x) = vertexAt x j := by
        change X.map (SimplexCategory.δ 0).op (X.map (SimplexCategory.mkOfLe i j hij).op x) = _
        rw [← Functor.map_comp_apply, ← op_comp, δ_mkOfLe]
        rfl
      rwa [h₁, h₀] at h)
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply CategoryTheory.nerve.ext_of_isThin
    funext i
    change v (X.map (SimplexCategory.const ⦋0⦌ e.unop i).op (X.map θ x)) =
      v (X.map (SimplexCategory.const ⦋0⦌ d.unop (θ.unop.toOrderHom i)).op x)
    rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop θ, ← op_comp,
      SimplexCategory.const_comp]
    rfl

theorem vertexValue_nerveOfMonotone (X : SSet.{0}) (v : X _⦋0⦌ → P)
    (hv : ∀ e : X _⦋1⦌, v (X.δ 1 e) ≤ v (X.δ 0 e)) (z : X _⦋0⦌) :
    vertexValue ((nerveOfMonotone X v hv).app _ z) = v z := by
  change v (vertexAt (d := ⦋0⦌) z 0) = v z
  rw [vertexAt_zero]

variable {K Y : SSet.{0}}

open Classical in
/-- The value at a vertex of a join of the maps `a` on the left and `b` on the right. -/
def joinVertexValue (a : K ⟶ nerve P) (b : Y ⟶ nerve P) (z : (simplicialJoin K Y) _⦋0⦌) : P :=
  if h : ∃ k, (simplicialJoinInl K Y).app _ k = z then vertexValue (a.app _ h.choose)
  else vertexValue (b.app _ ((join_vertex_cases K Y z).resolve_left h).choose)

theorem joinVertexValue_inl (a : K ⟶ nerve P) (b : Y ⟶ nerve P) (k : K _⦋0⦌) :
    joinVertexValue a b ((simplicialJoinInl K Y).app _ k) = vertexValue (a.app _ k) := by
  have h : ∃ k', (simplicialJoinInl K Y).app _ k' = (simplicialJoinInl K Y).app _ k := ⟨k, rfl⟩
  unfold joinVertexValue
  split_ifs with h'
  · rw [app_injective_of_mono _ _ h'.choose_spec]
  · exact absurd h h'

theorem joinVertexValue_inr (a : K ⟶ nerve P) (b : Y ⟶ nerve P) (y : Y _⦋0⦌) :
    joinVertexValue a b ((simplicialJoinInr K Y).app _ y) = vertexValue (b.app _ y) := by
  have h : ¬ ∃ k, (simplicialJoinInl K Y).app _ k = (simplicialJoinInr K Y).app _ y :=
    fun ⟨k, hk⟩ ↦ join_inl_ne_inr K Y k y hk
  unfold joinVertexValue
  split_ifs with h'
  · exact absurd h' h
  · rw [app_injective_of_mono _ _ ((join_vertex_cases K Y _).resolve_left h').choose_spec]

private theorem join_map_inl_pt (k : K _⦋0⦌) (y : Y _⦋0⦌) :
    (simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm k ×ₘ SSet.yonedaEquiv.symm y)).app _
      ((simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0]).app _ pt) = (simplicialJoinInl K Y).app _ k := by
  have h := ConcreteCategory.congr_hom (congr_app (simplicialJoinInl_naturality
    (SSet.yonedaEquiv.symm k) (SSet.yonedaEquiv.symm y)) (op ⦋0⦌)) pt
  refine h.trans ?_
  change (simplicialJoinInl K Y).app _
    ((SSet.yonedaEquiv.symm k).app _ (SSet.yonedaEquiv (𝟙 _))) = _
  rw [SSet.yonedaEquiv_symm_app_id (n := 0)]

private theorem join_map_inr_pt (k : K _⦋0⦌) (y : Y _⦋0⦌) :
    (simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm k ×ₘ SSet.yonedaEquiv.symm y)).app _
      ((simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0]).app _ pt) = (simplicialJoinInr K Y).app _ y := by
  have h := ConcreteCategory.congr_hom (congr_app (simplicialJoinInr_naturality
    (SSet.yonedaEquiv.symm k) (SSet.yonedaEquiv.symm y)) (op ⦋0⦌)) pt
  refine h.trans ?_
  change (simplicialJoinInr K Y).app _
    ((SSet.yonedaEquiv.symm y).app _ (SSet.yonedaEquiv (𝟙 _))) = _
  rw [SSet.yonedaEquiv_symm_app_id (n := 0)]

private theorem app_δ {X Z : SSet.{0}} (f : X ⟶ Z) (i : Fin 2) (e : X _⦋1⦌) :
    f.app _ (X.δ i e) = Z.δ i (f.app _ e) :=
  ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op) e

/-- Maps on the two factors of a join into the nerve of a preorder extend over the join when
every value on the left lies below every value on the right. -/
def joinToNerve (a : K ⟶ nerve P) (b : Y ⟶ nerve P)
    (h : ∀ k y, vertexValue (a.app _ k) ≤ vertexValue (b.app _ y)) :
    simplicialJoin K Y ⟶ nerve P :=
  nerveOfMonotone _ (joinVertexValue a b) (by
    intro e
    rcases join_edge_cases K Y e with ⟨e', rfl⟩ | ⟨e', rfl⟩ | ⟨k, y, e', rfl⟩
    · rw [← app_δ, ← app_δ, joinVertexValue_inl, joinVertexValue_inl]
      exact vertexValue_le_of_edge a e'
    · rw [← app_δ, ← app_δ, joinVertexValue_inr, joinVertexValue_inr]
      exact vertexValue_le_of_edge b e'
    · rw [← app_δ, ← app_δ]
      rcases pointJoin_edge e' with he | ⟨h₁, h₀⟩
      · rw [he]
      · rw [h₁, h₀, join_map_inl_pt, join_map_inr_pt, joinVertexValue_inl, joinVertexValue_inr]
        exact h k y)

theorem vertexValue_joinToNerve_inl (a : K ⟶ nerve P) (b : Y ⟶ nerve P)
    (h : ∀ k y, vertexValue (a.app _ k) ≤ vertexValue (b.app _ y)) (k : K _⦋0⦌) :
    vertexValue ((joinToNerve a b h).app _ ((simplicialJoinInl K Y).app _ k)) =
      vertexValue (a.app _ k) := by
  rw [joinToNerve, vertexValue_nerveOfMonotone, joinVertexValue_inl]

theorem vertexValue_joinToNerve_inr (a : K ⟶ nerve P) (b : Y ⟶ nerve P)
    (h : ∀ k y, vertexValue (a.app _ k) ≤ vertexValue (b.app _ y)) (y : Y _⦋0⦌) :
    vertexValue ((joinToNerve a b h).app _ ((simplicialJoinInr K Y).app _ y)) =
      vertexValue (b.app _ y) := by
  rw [joinToNerve, vertexValue_nerveOfMonotone, joinVertexValue_inr]

theorem joinToNerve_inl (a : K ⟶ nerve P) (b : Y ⟶ nerve P)
    (h : ∀ k y, vertexValue (a.app _ k) ≤ vertexValue (b.app _ y)) :
    simplicialJoinInl K Y ≫ joinToNerve a b h = a :=
  nerve_hom_ext fun k ↦ vertexValue_joinToNerve_inl a b h k

theorem joinToNerve_inr (a : K ⟶ nerve P) (b : Y ⟶ nerve P)
    (h : ∀ k y, vertexValue (a.app _ k) ≤ vertexValue (b.app _ y)) :
    simplicialJoinInr K Y ≫ joinToNerve a b h = b :=
  nerve_hom_ext fun y ↦ vertexValue_joinToNerve_inr a b h y

/-- The edge of `Δ⁰ ⋆ Δ⁰` from the left point to the right point. -/
def pointJoinEdge : (simplicialJoin (Δ[0] : SSet.{0}) Δ[0]) _⦋1⦌ :=
  (simplicialJoinStdIso.{0} 0 0).inv.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))

/-- A map from a join into the nerve of a preorder takes every left vertex below every right
vertex. -/
theorem vertexValue_inl_le_inr (G : simplicialJoin K Y ⟶ nerve P) (k : K _⦋0⦌)
    (y : Y _⦋0⦌) :
    vertexValue (G.app _ ((simplicialJoinInl K Y).app _ k)) ≤
      vertexValue (G.app _ ((simplicialJoinInr K Y).app _ y)) := by
  let ι := simplicialJoinStdIso.{0} 0 0
  let m := simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm k ×ₘ SSet.yonedaEquiv.symm y)
  have hδ (i : Fin 2) : ι.hom.app _
      ((simplicialJoin (Δ[0] : SSet.{0}) Δ[0]).δ i pointJoinEdge) =
        (Δ[1] : SSet.{0}).δ i (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    rw [app_δ, pointJoinEdge]
    change (Δ[1] : SSet.{0}).δ i ((ι.inv ≫ ι.hom).app _ _) = _
    rw [ι.inv_hom_id]
    rfl
  rcases pointJoin_edge pointJoinEdge with he | ⟨h₁, h₀⟩
  · exfalso
    have h' := congrArg (ι.hom.app _) he
    rw [hδ, hδ] at h'
    have h'' := congrArg stdSimplex.obj₀Equiv h'
    exact absurd h'' (by decide)
  · have hle := vertexValue_le_of_edge G (m.app _ pointJoinEdge)
    rwa [← app_δ m 1 pointJoinEdge, ← app_δ m 0 pointJoinEdge, h₁, h₀, join_map_inl_pt,
      join_map_inr_pt] at hle

end PosetNerve

/-! ## Colimits in the nerve of a preorder -/

section PosetColimits

variable {P : Type} [Preorder P] {K : SSet.{0}} (p : K ⟶ nerve P)

/-- The apex of a cocone in the nerve of a preorder. -/
abbrev apex (c : (simplicialUndercategory p) _⦋0⦌) : P :=
  vertexValue ((simplicialUndercategoryProjection p).app _ c)

/-- The apex of a cocone is the value of its join extension at the cone point. -/
theorem apex_eq (c : (simplicialUndercategory p) _⦋0⦌) :
    apex p c = vertexValue ((simplicialUndercategoryVertexEquiv p c).val.app _
      ((simplicialJoinInr K (Δ[0] : SSet.{0})).app _ pt)) := by
  have h := congrArg SSet.yonedaEquiv
    (simplicialUndercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm c))
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp] at h
  rw [apex, h]
  rfl

/-- Every value of a diagram lies below the apex of each cocone. -/
theorem le_apex (c : (simplicialUndercategory p) _⦋0⦌) (k : K _⦋0⦌) :
    vertexValue (p.app _ k) ≤ apex p c := by
  have h := vertexValue_inl_le_inr (simplicialUndercategoryVertexEquiv p c).val k pt
  rw [← apex_eq] at h
  have hk := ConcreteCategory.congr_hom
    (congr_app (simplicialUndercategoryVertexEquiv p c).property (op ⦋0⦌)) k
  change (simplicialUndercategoryVertexEquiv p c).val.app _
    ((simplicialJoinInl K (Δ[0] : SSet.{0})).app _ k) = p.app _ k at hk
  rwa [hk] at h

/-- The apex of a colimit lies below the apex of every cocone. -/
theorem apex_le_of_isInfinityColimit {c : (simplicialUndercategory p) _⦋0⦌}
    (hc : IsInfinityColimit p c) (s : (simplicialUndercategory p) _⦋0⦌) :
    apex p c ≤ apex p s := by
  obtain ⟨e, h₁, h₀⟩ := LeanFormalizations.Quasicategories.IsInitial.exists_hom hc s
  have h := vertexValue_le_of_edge (simplicialUndercategoryProjection p) e
  rwa [h₁, h₀] at h

private abbrev boundaryVertex {n : ℕ} (v : (Δ[n + 1] : SSet.{0}) _⦋0⦌) :
    (∂Δ[n + 1] : SSet.{0}) _⦋0⦌ :=
  ⟨v, by
    rw [SSet.boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    trivial⟩

/-- A cocone whose apex lies below the apex of every cocone is a colimit. -/
theorem isInfinityColimit_of_forall_le {c : (simplicialUndercategory p) _⦋0⦌}
    (h : ∀ s, apex p c ≤ apex p s) : IsInfinityColimit p c := by
  rw [IsInfinityColimit, LeanFormalizations.Quasicategories.isInitial_iff_boundary]
  intro n f hf
  let F := simplicialUndercategoryHomEquiv p _ f
  let π := simplicialUndercategoryProjection p
  have hb : ∀ ε : (Δ[n + 1] : SSet.{0}) _⦋1⦌,
      apex p (f.app _ (boundaryVertex ((Δ[n + 1] : SSet.{0}).δ 1 ε))) ≤
        apex p (f.app _ (boundaryVertex ((Δ[n + 1] : SSet.{0}).δ 0 ε))) := by
    intro ε
    by_cases h0 : stdSimplex.asOrderHom ε 0 = 0
    · have hv : boundaryVertex ((Δ[n + 1] : SSet.{0}).δ 1 ε) =
          LeanFormalizations.Quasicategories.boundaryFirstVertex n := by
        apply Subtype.ext
        apply stdSimplex.obj₀Equiv.injective
        exact h0
      rw [hv, hf]
      exact h _
    · have hε : ε ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).obj (op ⦋1⦌) := by
        intro hs
        obtain ⟨i, hi⟩ := hs 0
        apply h0
        apply le_antisymm _ (Fin.zero_le _)
        rw [← hi]
        exact stdSimplex.monotone_apply ε (Fin.zero_le i)
      have := vertexValue_le_of_edge (f ≫ π) ⟨ε, hε⟩
      exact this
  let b : (Δ[n + 1] : SSet.{0}) ⟶ nerve P :=
    nerveOfMonotone _ (fun v ↦ apex p (f.app _ (boundaryVertex v))) hb
  have hpb : ∀ k v, vertexValue (p.app _ k) ≤ vertexValue (b.app _ v) := by
    intro k v
    rw [vertexValue_nerveOfMonotone]
    exact le_apex p _ k
  let G := joinToNerve p b hpb
  have hF : simplicialJoinBifunctor.map (𝟙 K ×ₘ (∂Δ[n + 1]).ι) ≫ G = F.val := by
    apply nerve_hom_ext
    intro z
    rcases join_vertex_cases K _ z with ⟨k, rfl⟩ | ⟨v, rfl⟩
    · have h₁ := ConcreteCategory.congr_hom (congr_app
        ((simplicialJoinInl_naturality (𝟙 K) (∂Δ[n + 1]).ι).trans (Category.id_comp _))
          (op ⦋0⦌)) k
      have h₂ := ConcreteCategory.congr_hom (congr_app F.property (op ⦋0⦌)) k
      change (simplicialJoinBifunctor.map (𝟙 K ×ₘ (∂Δ[n + 1]).ι)).app _
        ((simplicialJoinInl K _).app _ k) = (simplicialJoinInl K _).app _ k at h₁
      change F.val.app _ ((simplicialJoinInl K _).app _ k) = p.app _ k at h₂
      change vertexValue (G.app _ ((simplicialJoinBifunctor.map (𝟙 K ×ₘ (∂Δ[n + 1]).ι)).app _
        ((simplicialJoinInl K _).app _ k))) = vertexValue (F.val.app _ _)
      rw [h₁, h₂]
      exact vertexValue_joinToNerve_inl p b hpb k
    · have h₁ := ConcreteCategory.congr_hom (congr_app
        (simplicialJoinInr_naturality (𝟙 K) (∂Δ[n + 1]).ι) (op ⦋0⦌)) v
      have h₂ := ConcreteCategory.congr_hom (congr_app
        (simplicialUndercategoryProjection_homEquiv p f) (op ⦋0⦌)) v
      change (simplicialJoinBifunctor.map (𝟙 K ×ₘ (∂Δ[n + 1]).ι)).app _
        ((simplicialJoinInr K _).app _ v) =
          (simplicialJoinInr K _).app _ ((∂Δ[n + 1]).ι.app _ v) at h₁
      change π.app _ (f.app _ v) = F.val.app _ ((simplicialJoinInr K _).app _ v) at h₂
      change vertexValue (G.app _ ((simplicialJoinBifunctor.map (𝟙 K ×ₘ (∂Δ[n + 1]).ι)).app _
        ((simplicialJoinInr K _).app _ v))) = vertexValue (F.val.app _ _)
      rw [h₁, ← h₂]
      exact (vertexValue_joinToNerve_inr p b hpb _).trans
        (vertexValue_nerveOfMonotone _ _ hb _)
  let g := (simplicialUndercategoryHomEquiv p _).symm ⟨G, joinToNerve_inl p b hpb⟩
  refine ⟨g, ?_⟩
  apply (simplicialUndercategoryHomEquiv p _).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_naturality]
  simp only [g, Equiv.apply_symm_apply]
  exact hF

/-- In the nerve of a preorder, a cocone is a colimit exactly when its apex lies below the apex
of every cocone. -/
theorem isInfinityColimit_iff_forall_le (c : (simplicialUndercategory p) _⦋0⦌) :
    IsInfinityColimit p c ↔ ∀ s, apex p c ≤ apex p s :=
  ⟨apex_le_of_isInfinityColimit p, isInfinityColimit_of_forall_le p⟩

/-- The cocone with apex `x` given by the join of `p` with the constant map at `x`. -/
def coconeAt (x : P) (hx : ∀ k, vertexValue (p.app _ k) ≤ x) :
    (simplicialUndercategory p) _⦋0⦌ :=
  (simplicialUndercategoryVertexEquiv p).symm
    ⟨joinToNerve p (SSet.const (show (nerve P) _⦋0⦌ from ComposableArrows.mk₀ x))
        fun k _ ↦ hx k,
      joinToNerve_inl p _ _⟩

theorem apex_coconeAt (x : P) (hx : ∀ k, vertexValue (p.app _ k) ≤ x) :
    apex p (coconeAt p x hx) = x := by
  rw [apex_eq, coconeAt, Equiv.apply_symm_apply]
  exact (vertexValue_joinToNerve_inr p _ (fun k _ ↦ hx k) pt).trans rfl

end PosetColimits

/-! ## Definition 1.2.13.4 and the shared cones and cocones -/

-- The trivial Kan fibration form of Definition 1.2.12.3 for the point undercategory of `c`.
example {K C : SSet.{u}} (p : K ⟶ C) (c : (simplicialUndercategory p) _⦋0⦌) :
    IsInfinityColimit p c ↔ trivialKanFibrations (simplicialUndercategoryProjection
      (SSet.const c : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p)) :=
  isInfinityColimit_iff_trivialKanFibrations p c

-- In a quasicategory the identity cocone is a colimit of a one-vertex diagram.
example {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    IsInfinityColimit (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
      (LeanFormalizations.Quasicategories.pointUndercategoryIdentity x) :=
  LeanFormalizations.Quasicategories.isInitial_pointUndercategoryIdentity x

/-! ## The coproduct of two propositions is their disjunction -/

section Coproduct

/-- Two vertices, as the nerve of a discrete category. -/
abbrev Two : SSet.{0} := nerve (Discrete Bool)

/-- The diagram in `Prop` with values `A` and `B`. -/
def pairDiagram (A B : Prop) : Two ⟶ nerve Prop :=
  nerveMap (Discrete.functor fun b : Bool ↦ if b then A else B)

theorem pairDiagram_le (A B : Prop) (k : Two _⦋0⦌) :
    vertexValue ((pairDiagram A B).app _ k) ≤ (A ∨ B) := by
  change (if (k.obj 0).as then A else B) → A ∨ B
  split_ifs
  · exact Or.inl
  · exact Or.inr

/-- The cocone on `A` and `B` with apex `A ∨ B`. -/
def disjunctionCocone (A B : Prop) : (simplicialUndercategory (pairDiagram A B)) _⦋0⦌ :=
  coconeAt (pairDiagram A B) (A ∨ B) (pairDiagram_le A B)

/-- The disjunction is a coproduct in the nerve of `Prop`. -/
theorem isInfinityColimit_disjunctionCocone (A B : Prop) :
    IsInfinityColimit (pairDiagram A B) (disjunctionCocone A B) := by
  rw [isInfinityColimit_iff_forall_le]
  intro s
  rw [disjunctionCocone, apex_coconeAt]
  rintro (hA | hB)
  · exact le_apex (pairDiagram A B) s (ComposableArrows.mk₀ (Discrete.mk true)) hA
  · exact le_apex (pairDiagram A B) s (ComposableArrows.mk₀ (Discrete.mk false)) hB

/-- A cocone in `Prop` is a coproduct of `A` and `B` exactly when its apex is implied by
`A ∨ B`. -/
theorem isInfinityColimit_pairDiagram_iff (A B : Prop)
    (c : (simplicialUndercategory (pairDiagram A B)) _⦋0⦌) :
    IsInfinityColimit (pairDiagram A B) c ↔ (apex (pairDiagram A B) c → A ∨ B) := by
  rw [isInfinityColimit_iff_forall_le]
  constructor
  · intro h
    have := h (disjunctionCocone A B)
    rwa [disjunctionCocone, apex_coconeAt] at this
  · intro h s hc
    have hs := apex_le_of_isInfinityColimit _ (isInfinityColimit_disjunctionCocone A B) s
    rw [disjunctionCocone, apex_coconeAt] at hs
    exact hs (h hc)

/-- A non-example: the cocone on `False` and `False` with apex `True` is not a colimit. -/
theorem not_isInfinityColimit_true :
    ¬ IsInfinityColimit (pairDiagram False False)
      (coconeAt (pairDiagram False False) True fun _ _ ↦ trivial) := by
  rw [isInfinityColimit_pairDiagram_iff, apex_coconeAt]
  intro h
  exact (h trivial).elim id id

-- The same non-example through the universal property of the actual colimit.
example : ¬ IsColimitDiagram ((simplicialUndercategoryVertexEquiv (pairDiagram False False)
    (coconeAt (pairDiagram False False) True fun _ _ ↦ trivial)).val) := by
  rw [← isInfinityColimit_iff_isColimitDiagram]
  exact not_isInfinityColimit_true

/-! ### Remark 1.2.13.5 for the coproduct -/

example (A B : Prop) :
    KanComplex (fullSubcategory _ (infinityColimits (pairDiagram A B)) : SSet.{0}) ∧
      trivialKanFibrations
        (terminal.from (fullSubcategory _ (infinityColimits (pairDiagram A B)) : SSet.{0})) :=
  fullSubcategory_infinityColimits_contractibleKan ⟨_, isInfinityColimit_disjunctionCocone A B⟩

example (A B : Prop) :
    IsColimitDiagram (simplicialUndercategoryVertexEquiv (pairDiagram A B)
      (disjunctionCocone A B)).val :=
  (isInfinityColimit_iff_isColimitDiagram _ _).1 (isInfinityColimit_disjunctionCocone A B)

/-! ### Remark 1.2.13.7 for the coproduct

The full subcategory of `Prop` on the propositions that imply `A ∨ B` contains `A`, `B` and
`A ∨ B`, so the disjunction is also a coproduct there. -/

/-- The propositions that imply `A ∨ B`. -/
def belowDisjunction (A B : Prop) : ObjectProperty (nerve Prop).HomotopyCategory :=
  fun X ↦ vertexValue (SSet.HomotopyCategory.objEquiv X) → A ∨ B

theorem range_pairDiagram_le (A B : Prop) :
    SSet.Subcomplex.range (pairDiagram A B) ≤
      fullSubcategory (nerve Prop) (belowDisjunction A B) := by
  rintro d _ ⟨x, rfl⟩ v
  have h : (pairDiagram A B).app _ (Two.map v.op x) =
      (nerve Prop).map v.op ((pairDiagram A B).app d x) :=
    ConcreteCategory.congr_hom ((pairDiagram A B).naturality v.op) x
  have hle := pairDiagram_le A B (Two.map v.op x)
  rw [h] at hle
  exact hle

/-- The pair of propositions as a diagram in the full subcategory. -/
def pairDiagramBelow (A B : Prop) : Two ⟶ (fullSubcategory (nerve Prop) (belowDisjunction A B)) :=
  SSet.Subcomplex.lift (pairDiagram A B) (range_pairDiagram_le A B)

example (A B : Prop) :
    ∃ c₀ : (simplicialUndercategory (pairDiagramBelow A B)) _⦋0⦌,
      (simplicialUndercategoryPostcomp (pairDiagramBelow A B)
        (fullSubcategory (nerve Prop) (belowDisjunction A B)).ι).app (op ⦋0⦌) c₀ =
          disjunctionCocone A B ∧
        IsInfinityColimit (pairDiagramBelow A B) c₀ ∧
        IsColimitDiagram ((simplicialUndercategoryVertexEquiv (pairDiagramBelow A B) c₀).val) := by
  obtain ⟨c₀, hc₀, hC⟩ :=
    exists_isInfinityColimit_of_fullSubcategory _ (pairDiagramBelow A B) (disjunctionCocone A B)
      (isInfinityColimit_disjunctionCocone A B) (by
        change apex (pairDiagram A B) (disjunctionCocone A B) → A ∨ B
        rw [disjunctionCocone, apex_coconeAt]
        exact id)
  refine ⟨c₀, hc₀, hC, ?_⟩
  apply isColimitDiagram_of_fullSubcategory_inclusion _
  rw [← simplicialUndercategoryVertexEquiv_postcomp, hc₀]
  exact (isInfinityColimit_iff_isColimitDiagram _ _).1 (isInfinityColimit_disjunctionCocone A B)

-- The pullback square of Remark 1.2.13.7 for this full subcategory.
example (A B : Prop) :
    IsPullback (simplicialUndercategoryPostcomp (pairDiagramBelow A B)
        (fullSubcategory (nerve Prop) (belowDisjunction A B)).ι)
      (simplicialUndercategoryProjection (pairDiagramBelow A B))
      (simplicialUndercategoryProjection (pairDiagram A B))
      (fullSubcategory (nerve Prop) (belowDisjunction A B)).ι :=
  isPullback_simplicialUndercategory_fullSubcategory _ (pairDiagramBelow A B)

/-! ### The coproduct in the printed sense

The nerve of `Prop` is a quasicategory, so the colimits above are exactly the initial objects
of the undercategory in the sense of the dual of Definition 1.2.12.1
(`HigherToposTheory.Chapter4.InfinityColimitComparison`). -/

example (A B : Prop) : SimplicialMap.IsHInitial (disjunctionCocone A B) :=
  (isInfinityColimit_iff_isHInitial _ _).1 (isInfinityColimit_disjunctionCocone A B)

-- The non-example in the printed sense.
example : ¬ SimplicialMap.IsHInitial
    (coconeAt (pairDiagram False False) True fun _ _ ↦ trivial) := by
  rw [← isInfinityColimit_iff_isHInitial]
  exact not_isInfinityColimit_true

-- Remark 1.2.13.7 in the printed sense.
example (A B : Prop) :
    ∃ c₀ : (simplicialUndercategory (pairDiagramBelow A B)) _⦋0⦌,
      (simplicialUndercategoryPostcomp (pairDiagramBelow A B)
        (fullSubcategory (nerve Prop) (belowDisjunction A B)).ι).app (op ⦋0⦌) c₀ =
          disjunctionCocone A B ∧
        SimplicialMap.IsHInitial c₀ :=
  exists_isHInitial_of_fullSubcategory _ (pairDiagramBelow A B) (disjunctionCocone A B)
    ((isInfinityColimit_iff_isHInitial _ _).1 (isInfinityColimit_disjunctionCocone A B)) (by
      change apex (pairDiagram A B) (disjunctionCocone A B) → A ∨ B
      rw [disjunctionCocone, apex_coconeAt]
      exact id)

end Coproduct

/-! ## Proposition 1.2.13.8 -/

-- A one-vertex diagram in an overcategory of a quasicategory has a colimit, lying over the
-- identity cocone of its image.
example {T C : SSet.{u}} [C.Quasicategory] (q : T ⟶ C) (v : (simplicialOvercategory q) _⦋0⦌) :
    ∃ c, IsInfinityColimit (SSet.const v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q) c := by
  obtain ⟨c, hc, -⟩ := exists_isInfinityColimit_of_exists_isInfinityColimit_postcomp q
    (SSet.const v) (by
      rw [SSet.const_comp]
      exact ⟨_, LeanFormalizations.Quasicategories.isInitial_pointUndercategoryIdentity _⟩)
  exact ⟨c, hc⟩

example {K T C : SSet.{u}} (q : T ⟶ C)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q)
    (hf : IsColimitDiagram (f ≫ simplicialOvercategoryProjection q)) : IsColimitDiagram f :=
  isColimitDiagram_of_isColimitDiagram_comp_projection q f hf

-- Both halves of (2) for a one-vertex diagram in an overcategory of a quasicategory: a cocone
-- is a colimit exactly when its image is a colimit of the image vertex.
example {T C : SSet.{u}} [C.Quasicategory] (q : T ⟶ C) (v : (simplicialOvercategory q) _⦋0⦌)
    (c : (simplicialUndercategory
      (SSet.const v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q)) _⦋0⦌) :
    IsInfinityColimit (SSet.const v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q) c ↔
      IsInfinityColimit ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q) ≫
        simplicialOvercategoryProjection q)
        ((simplicialUndercategoryPostcomp _ (simplicialOvercategoryProjection q)).app
          (op ⦋0⦌) c) :=
  isInfinityColimit_iff_isInfinityColimit_postcomp q _ (by
    rw [SSet.const_comp]
    exact ⟨_, LeanFormalizations.Quasicategories.isInitial_pointUndercategoryIdentity _⟩) c

/-! ### Proposition 1.2.13.8 in the nerve of `Prop`

Let `q : T ⟶ nerve Prop` and let `p` be a diagram in the overcategory of `q` whose image in
`Prop` is the pair `A`, `B`. A cocone on `p` is a colimit exactly when its image in `Prop` is a
colimit of the pair, that is, when the apex of that image implies `A ∨ B`. The concrete
instance below takes for `q` the point `A ∨ B`. -/

example (A B : Prop) (T : SSet.{0}) (q : T ⟶ nerve Prop)
    (p : Two ⟶ simplicialOvercategory q)
    (hp : p ≫ simplicialOvercategoryProjection q = pairDiagram A B)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    IsInfinityColimit p c ↔ IsInfinityColimit (p ≫ simplicialOvercategoryProjection q)
      ((simplicialUndercategoryPostcomp p (simplicialOvercategoryProjection q)).app
        (op ⦋0⦌) c) :=
  isInfinityColimit_iff_isInfinityColimit_postcomp q p (by
    rw [hp]
    exact ⟨_, isInfinityColimit_disjunctionCocone A B⟩) c

/-- The point `A ∨ B` of the nerve of `Prop`. -/
abbrev disjunctionPoint (A B : Prop) : (Δ[0] : SSet.{0}) ⟶ nerve Prop :=
  SSet.const (ComposableArrows.mk₀ (A ∨ B))

/-- The pair `A`, `B` as a diagram over the point `A ∨ B`. -/
def pairOverDisjunction (A B : Prop) : Two ⟶ simplicialOvercategory (disjunctionPoint A B) :=
  (simplicialOvercategoryHomEquiv _ Two).symm
    ⟨joinToNerve (pairDiagram A B) (disjunctionPoint A B) fun k _ ↦ pairDiagram_le A B k,
      joinToNerve_inr _ _ _⟩

theorem pairOverDisjunction_projection (A B : Prop) :
    pairOverDisjunction A B ≫ simplicialOvercategoryProjection _ = pairDiagram A B := by
  rw [simplicialOvercategoryProjection_homEquiv, pairOverDisjunction, Equiv.apply_symm_apply]
  exact joinToNerve_inl _ _ fun k _ ↦ pairDiagram_le A B k

-- Over the point `A ∨ B`, a cocone on the pair is a colimit exactly when the apex of its image
-- in `Prop` implies `A ∨ B`.
example (A B : Prop) (c : (simplicialUndercategory (pairOverDisjunction A B)) _⦋0⦌) :
    IsInfinityColimit (pairOverDisjunction A B) c ↔
      (apex (pairOverDisjunction A B ≫ simplicialOvercategoryProjection _)
        ((simplicialUndercategoryPostcomp _ (simplicialOvercategoryProjection _)).app
          (op ⦋0⦌) c) → A ∨ B) := by
  rw [isInfinityColimit_iff_isInfinityColimit_postcomp _ _ (by
    rw [pairOverDisjunction_projection]
    exact ⟨_, isInfinityColimit_disjunctionCocone A B⟩) c]
  generalize (simplicialUndercategoryPostcomp _ (simplicialOvercategoryProjection _)).app
    (op ⦋0⦌) c = c'
  revert c'
  rw [pairOverDisjunction_projection]
  exact isInfinityColimit_pairDiagram_iff A B

end

end InfinityColimitsTests
