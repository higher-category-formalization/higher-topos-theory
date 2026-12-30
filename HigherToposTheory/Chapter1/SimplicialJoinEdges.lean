module

public import HigherToposTheory.Chapter1.SimplicialJoin
public import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms

/-!
# The edges of a join

Every edge of a join `X ⋆ Y` of simplicial sets is an edge of `X`, an edge of `Y`, or the join
of a vertex of `X` and a vertex of `Y` (`simplicialJoin_edge_mem_range_cases`). It is used to
check that a map out of a join factors through a subcategory determined by its edges.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

private theorem terminalAugmentation_mem_range_of_eq_star' {X X' : SSet.{u}} (f : X ⟶ X')
    {a : AugmentedSimplexCategoryᵒᵖ} (ha : a = op WithInitial.star)
    (z : (LeanFormalizations.Quasicategories.terminalAugmentation.obj X').obj a) :
    z ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map f).app a) := by
  subst ha
  exact ⟨PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩

private theorem terminalAugmentation_mem_range_const {X : SSet.{u}}
    {a : AugmentedSimplexCategoryᵒᵖ} (ha : a = op (WithInitial.of ⦋0⦌))
    (z : (LeanFormalizations.Quasicategories.terminalAugmentation.obj X).obj a) :
    ∃ x : X _⦋0⦌, z ∈ Set.range
      ((LeanFormalizations.Quasicategories.terminalAugmentation.map
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).app a) := by
  subst ha
  let z' : X _⦋0⦌ := z
  refine ⟨z', stdSimplex.obj₀Equiv.symm 0, ?_⟩
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z' = z'
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    CategoryTheory.Functor.map_id]
  rfl

private theorem simplicialJoin_mem_range_inr_of_star {X Y : SSet.{u}} (d : SimplexCategoryᵒᵖ)
    (c : Fin (d.unop.len + 2)) (p : LeanFormalizations.Quasicategories.simplicialJoinCutTerms X Y d c)
    (hstar : (LeanFormalizations.Quasicategories.joinCutObject (WithInitial.of d.unop) c).left.1 =
      op WithInitial.star) :
    LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv X Y d ⟨c, p⟩ ∈ Set.range ((simplicialJoinInr X Y).app d) := by
  let E := ⊥_ SSet.{u}
  have hmem := (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff (initial.to X) (𝟙 Y) d c p).2
    ⟨terminalAugmentation_mem_range_of_eq_star' _ hstar p.1,
      ⟨p.2, by rw [CategoryTheory.Functor.map_id]; rfl⟩⟩
  obtain ⟨a, ha⟩ := hmem
  let : IsIso (simplicialJoinInr E Y) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInr_initial Y
  refine ⟨(inv (simplicialJoinInr E Y)).app d a, ?_⟩
  have h := simplicialJoinInr_naturality (initial.to X) (𝟙 Y)
  rw [Category.id_comp] at h
  have h' : inv (simplicialJoinInr E Y) ≫ simplicialJoinInr X Y =
      simplicialJoinBifunctor.map (initial.to X ×ₘ 𝟙 Y) := by
    rw [← h, IsIso.inv_hom_id_assoc]
  exact (ConcreteCategory.congr_hom (congr_app h' d) a).trans ha

private theorem simplicialJoin_mem_range_inl_of_star {X Y : SSet.{u}} (d : SimplexCategoryᵒᵖ)
    (c : Fin (d.unop.len + 2)) (p : LeanFormalizations.Quasicategories.simplicialJoinCutTerms X Y d c)
    (hstar : (LeanFormalizations.Quasicategories.joinCutObject (WithInitial.of d.unop) c).left.2 =
      op WithInitial.star) :
    LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv X Y d ⟨c, p⟩ ∈ Set.range ((simplicialJoinInl X Y).app d) := by
  let E := ⊥_ SSet.{u}
  have hmem := (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff (𝟙 X) (initial.to Y) d c p).2
    ⟨⟨p.1, by rw [CategoryTheory.Functor.map_id]; rfl⟩,
      terminalAugmentation_mem_range_of_eq_star' _ hstar p.2⟩
  obtain ⟨a, ha⟩ := hmem
  let : IsIso (simplicialJoinInl X E) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInl_initial X
  refine ⟨(inv (simplicialJoinInl X E)).app d a, ?_⟩
  have h := simplicialJoinInl_naturality (𝟙 X) (initial.to Y)
  rw [Category.id_comp] at h
  have h' : inv (simplicialJoinInl X E) ≫ simplicialJoinInl X Y =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ initial.to Y) := by
    rw [← h, IsIso.inv_hom_id_assoc]
  exact (ConcreteCategory.congr_hom (congr_app h' d) a).trans ha

/-- Every edge of a join `X ⋆ Y` is an edge of `X`, an edge of `Y`, or the image of an edge of
`Δ[0] ⋆ Δ[0]` under the join of two vertices `x ∈ X` and `y ∈ Y`. -/
theorem simplicialJoin_edge_mem_range_cases {X Y : SSet.{u}} (z : (simplicialJoin X Y) _⦋1⦌) :
    z ∈ Set.range ((simplicialJoinInl X Y).app _) ∨
      z ∈ Set.range ((simplicialJoinInr X Y).app _) ∨
      ∃ (x : X _⦋0⦌) (y : Y _⦋0⦌), z ∈ Set.range ((simplicialJoinBifunctor.map
        ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ×ₘ (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y))).app _) := by
  obtain ⟨⟨c, p⟩, rfl⟩ := (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv X Y (op ⦋1⦌)).surjective z
  have hcut := LeanFormalizations.Quasicategories.joinCutObject_left (WithInitial.of ⦋1⦌) c
  have hc : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by
    have := c.isLt
    change c.val < 3 at this
    omega
  rcases hc with hc | hc | hc
  · right; left
    apply simplicialJoin_mem_range_inr_of_star
    rw [congrArg Prod.fst hcut, hc]
    rfl
  · right; right
    obtain ⟨x, hx⟩ := terminalAugmentation_mem_range_const (X := X)
      (by rw [congrArg Prod.fst hcut, hc]; rfl) p.1
    obtain ⟨y, hy⟩ := terminalAugmentation_mem_range_const (X := Y)
      (by rw [congrArg Prod.snd hcut, hc]; rfl) p.2
    exact ⟨x, y, (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff _ _ _ c p).2 ⟨hx, hy⟩⟩
  · left
    apply simplicialJoin_mem_range_inl_of_star
    rw [congrArg Prod.snd hcut, hc]
    rfl

end

end HigherToposTheory
