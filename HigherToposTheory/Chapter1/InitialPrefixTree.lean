module

public import HigherToposTheory.Chapter1.CellTreeTransfiniteRetracts
public import HigherToposTheory.Chapter1.CompactArrowGenerators
import all HigherToposTheory.Chapter1.OrdinalSumColimits
import all HigherToposTheory.Chapter1.CompactArrowGenerators
import HigherToposTheory.Chapter1.LowerCellSubtrees

/-!
# An initial prefix for a relative cell tree

Concatenate the compact pushout sequence presenting the original root and
the compact pushout sequence presenting the relative map. The good refinement
compares the inclusion of the lower prefix with the original arrow.
-/

public section

open CategoryTheory Limits MorphismProperty Set

universe w v u

set_option backward.isDefEq.respectTransparency false

namespace HigherToposTheory

open CellTree

noncomputable section

variable {I J : Type w} [LinearOrder I] [LinearOrder J]

private abbrev leftVertex (i : I) : I ⊕ₗ J := toLex (Sum.inl i)
private abbrev rightVertex (j : J) : I ⊕ₗ J := toLex (Sum.inr j)

private def leftSegment (i : I) :
    Set.Iio i ≃o Set.Iio (leftVertex (J := J) i) where
  toFun a := ⟨leftVertex a.val, Sum.Lex.inl_lt_inl_iff.mpr a.property⟩
  invFun a := by
    rcases h : ofLex a.val with x | x
    · exact ⟨x, Sum.lex_inl_inl.mp (h ▸ Sum.Lex.lt_def.mp a.property)⟩
    · exact False.elim (Sum.lex_inr_inl (h ▸ Sum.Lex.lt_def.mp a.property))
  left_inv _ := rfl
  right_inv a := by
    obtain ⟨a, ha⟩ := a
    change I ⊕ J at a
    cases a with
    | inl i => rfl
    | inr j => exact (Sum.Lex.not_inr_lt_inl ha).elim
  map_rel_iff' := Sum.Lex.inl_le_inl_iff

private def rightSegment (j : J) :
    (I ⊕ₗ Set.Iio j) ≃o Set.Iio (rightVertex (I := I) j) where
  toFun a := by
    rcases ofLex a with i | k
    · exact ⟨leftVertex i, Sum.Lex.inl_lt_inr _ _⟩
    · exact ⟨rightVertex k.val, Sum.Lex.inr_lt_inr_iff.mpr k.property⟩
  invFun a := by
    rcases h : ofLex a.val with i | k
    · exact leftVertex i
    · exact rightVertex ⟨k, Sum.lex_inr_inr.mp (h ▸ Sum.Lex.lt_def.mp a.property)⟩
  left_inv a := by
    change I ⊕ Set.Iio j at a
    cases a <;> rfl
  right_inv a := by
    obtain ⟨a, ha⟩ := a
    change I ⊕ J at a
    cases a <;> rfl
  map_rel_iff' := by
    intro a b
    change I ⊕ Set.Iio j at a b
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        change leftVertex (J := J) a ≤ leftVertex b ↔ leftVertex (J := Set.Iio j) a ≤ leftVertex b
        exact Sum.Lex.inl_le_inl_iff.trans Sum.Lex.inl_le_inl_iff.symm
      | inr b =>
        exact ⟨fun _ ↦ Sum.Lex.inl_le_inr _ _, fun _ ↦ Sum.Lex.inl_le_inr _ _⟩
    | inr a =>
      cases b with
      | inl b =>
        exact ⟨fun h ↦ (Sum.Lex.not_inr_le_inl h).elim, fun h ↦ (Sum.Lex.not_inr_le_inl h).elim⟩
      | inr b =>
        change rightVertex (I := I) a.val ≤ rightVertex b.val ↔ rightVertex (I := I) a ≤ rightVertex b
        exact Sum.Lex.inr_le_inr_iff.trans (@Sum.Lex.inr_le_inr_iff I (Set.Iio j) _ _ a b).symm

private abbrev leftBase : Set (I ⊕ₗ J) := Set.range (leftVertex (I := I) (J := J))

private theorem leftBase_lower : IsLowerSet (leftBase (I := I) (J := J)) := by
  rintro a _ h ⟨i, rfl⟩
  rcases Sum.Lex.le_def.mp h with h | h | _
  exact ⟨_, rfl⟩

private def leftBaseEquiv : I ≃o (leftBase (I := I) (J := J)) :=
  OrderIso.ofRelIsoLT (RelIso.ofSurjective
    (f := { toFun := fun i ↦ ⟨leftVertex i, Set.mem_range_self i⟩
            inj' := fun _ _ h ↦ Sum.inl.inj (congrArg ofLex (congrArg Subtype.val h))
            map_rel_iff' := Sum.Lex.inl_lt_inl_iff })
    (fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩))

private def univEquiv (A : Type w) [Preorder A] : A ≃o (Set.univ : Set A) :=
  { toEquiv := (Equiv.subtypeUnivEquiv (fun _ ↦ Set.mem_univ _)).symm
    map_rel_iff' := Iff.rfl }

variable {C : Type u} [Category.{v} C] [IsLocallyPresentable.{w} C]
  {R X Y : C} {S : MorphismProperty C} {τ : Cardinal.{w}} [Fact τ.IsRegular]

private theorem pushouts_latchingMap_of_whisker
    {A : Type w} [PartialOrder A] {J : Type w} [SmallCategory J]
    (F : A ⥤ Under R) (a : A) (e : J ≌ Set.Iio a)
    {c : Cocone (e.functor ⋙ restrict F (Set.Iio a))} (hc : IsColimit c)
    (m : c.pt ⟶ F.obj a)
    (hm : ∀ j, c.ι.app j ≫ m = F.map (homOfLE (e.functor.obj j).property.le))
    (hS : S.pushouts m.right) : S.pushouts (latchingMap F a).right := by
  let h := (colimit.isColimit (restrict F (Set.Iio a))).whiskerEquivalence e
  let q := hc.coconePointUniqueUpToIso h
  have hq : q.hom ≫ latchingMap F a = m := by
    apply hc.hom_ext
    intro j
    rw [← Category.assoc, IsColimit.comp_coconePointUniqueUpToIso_hom]
    exact (ι_latchingMap F a (e.functor.obj j)).trans (hm j).symm
  let : IsIso q.hom.right := (Under.forget _).map_isIso q.hom
  have eq : q.hom.right ≫ (latchingMap F a).right = m.right := congrArg Under.Hom.right hq
  exact (S.pushouts.cancel_left_of_respectsIso q.hom.right _).1 (eq.symm ▸ hS)

/-- A compact-root cell tree with a lower base presents a relative map.
Only the cells outside the base must belong to the given class. -/
structure CompactRootTreePresentation (S : MorphismProperty C) (τ : Cardinal.{w})
    [Fact τ.IsRegular] (f : Arrow C) where
  Vertex : Type w
  [order : PartialOrder Vertex]
  [wf : WellFoundedLT Vertex]
  root : C
  compactRoot : IsCardinalPresentable root τ
  tree : CellTree (⊤ : MorphismProperty C) root Vertex
  good : tree.IsKappaGood τ
  base : Set Vertex
  lower : IsLowerSet base
  cell_mem : ∀ a ∉ base, S (tree.cell a)
  iso : Arrow.mk (inclusion tree.diagram (Set.subset_univ base)).right ≅ f

attribute [instance] CompactRootTreePresentation.order CompactRootTreePresentation.wf

variable {f : X ⟶ Y} (hR : IsInitial R)
  (L : CompactPushoutSequence (⊤ : MorphismProperty C) τ (Under.mk (hR.to X)))
  (P : CompactPushoutSequence S τ (Under.mk f))

private def leftCocone : Cocone (L.diagram ⋙ Under.forget R) :=
  (Under.forget R).mapCocone (Cocone.mk _ L.terminalLegs)

private def rightCocone : Cocone P.diagram := Cocone.mk _ P.terminalLegs

private abbrev combinedDiagram : (L.Index ⊕ₗ P.Index) ⥤ C :=
  ordinalSumDiagram (leftCocone hR L) P.diagram

private abbrev rootedDiagram : (L.Index ⊕ₗ P.Index) ⥤ Under R :=
  combinedDiagram hR L P ⋙ (Under.equivalenceOfIsInitial hR).inverse

private theorem left_step (i : L.Index) :
    (compactArrows (⊤ : MorphismProperty C) τ).pushouts
      (latchingMap (rootedDiagram hR L P) (leftVertex i)).right := by
  let e := (leftSegment (J := P.Index) i).equivalence
  let F := (Under.equivalenceOfIsInitial hR).inverse
  let c := F.mapCocone ((Under.forget R).mapCocone (L.prefixCocone i))
  let : (Under.forget R).IsEquivalence := (Under.equivalenceOfIsInitial hR).isEquivalence_functor
  have hc := isColimitOfPreserves F (isColimitOfPreserves (Under.forget R) (L.prefixIsColimit i))
  let m := F.map ((L.prefixIsColimit i).desc ((Set.principalSegIio i).cocone L.diagram)).right
  apply pushouts_latchingMap_of_whisker (rootedDiagram hR L P) _ e (c := c) hc m _ (L.step i)
  intro a
  change F.map _ ≫ F.map _ = F.map _
  rw [← Functor.map_comp]
  exact congrArg (fun k ↦ F.map k.right)
    ((L.prefixIsColimit i).fac ((Set.principalSegIio i).cocone L.diagram) a)

private theorem right_step (j : P.Index) :
    (compactArrows S τ).pushouts
      (latchingMap (rootedDiagram hR L P) (rightVertex j)).right := by
  let e := (rightSegment (I := L.Index) j).equivalence
  let F := (Under.equivalenceOfIsInitial hR).inverse
  let c := F.mapCocone (ordinalSumCocone (leftCocone hR L) (P.prefixCocone j))
  let : (Under.forget R).IsEquivalence := (Under.equivalenceOfIsInitial hR).isEquivalence_functor
  let hl := isColimitOfPreserves (Under.forget R) L.terminalIsColimit
  have hc := isColimitOfPreserves F (isColimit_ordinalSumCocone (leftCocone hR L) hl (P.prefixIsColimit j))
  let D := e.functor ⋙ restrict (rootedDiagram hR L P) (Set.Iio (rightVertex j))
  let E := ordinalSumDiagram (leftCocone hR L) (earlierStages P.diagram j) ⋙ F
  let n : D ≅ E := NatIso.ofComponents
    (fun a ↦ by
      change L.Index ⊕ Set.Iio j at a
      cases a <;> exact Iso.refl _)
    (by
      intro a b f
      change L.Index ⊕ Set.Iio j at a b
      have h : Sum.Lex (· ≤ ·) (· ≤ ·) a b := leOfHom f
      cases h <;> change D.map f ≫ 𝟙 _ = 𝟙 _ ≫ E.map f <;>
        exact (Category.comp_id (D.map f)).trans (Category.id_comp (D.map f)).symm)
  let c' := (Cocone.precompose n.hom).obj c
  let hc' := (IsColimit.precomposeHomEquiv n c).symm hc
  let d := (P.prefixIsColimit j).desc ((Set.principalSegIio j).cocone P.diagram)
  apply pushouts_latchingMap_of_whisker (rootedDiagram hR L P) _ e (c := c') hc'
    (F.map d.right) _ (P.step j)
  intro a
  change L.Index ⊕ Set.Iio j at a
  cases a with
  | inl a =>
    change (𝟙 _ ≫ F.map (_ ≫ _)) ≫ F.map _ = F.map (_ ≫ _)
    rw [Category.id_comp, ← Functor.map_comp, Category.assoc, Under.w d]
    rfl
  | inr a =>
    change (𝟙 _ ≫ F.map _) ≫ F.map _ = F.map _
    rw [Category.id_comp, ← Functor.map_comp]
    exact congrArg (fun k ↦ F.map k.right)
      ((P.prefixIsColimit j).fac ((Set.principalSegIio j).cocone P.diagram) a)

private def cellProperty (i : L.Index ⊕ₗ P.Index) : MorphismProperty C :=
  match ofLex i with
  | .inl _ => compactArrows (⊤ : MorphismProperty C) τ
  | .inr _ => compactArrows S τ

private theorem step (i : L.Index ⊕ₗ P.Index) :
    (cellProperty hR L P i).pushouts (latchingMap (rootedDiagram hR L P) i).right := by
  change L.Index ⊕ P.Index at i
  cases i with
  | inl i => exact left_step hR L P i
  | inr i => exact right_step hR L P i

private def combinedTree : CellTree (⊤ : MorphismProperty C) R (L.Index ⊕ₗ P.Index) := by
  choose A B f a b hf hsq using step hR L P
  exact ⟨rootedDiagram hR L P, A, B, f, (fun _ ↦ trivial), a, b, fun i ↦ (hsq i).flip⟩

private def baseIso :
    colimit (restrict (rootedDiagram hR L P) (leftBase (I := L.Index) (J := P.Index))) ≅
      (Under.equivalenceOfIsInitial hR).inverse.obj X := by
  let F := (Under.equivalenceOfIsInitial hR).inverse
  let : (Under.forget R).IsEquivalence := (Under.equivalenceOfIsInitial hR).isEquivalence_functor
  let hc := isColimitOfPreserves F (isColimitOfPreserves (Under.forget R) L.terminalIsColimit)
  exact ((colimit.isColimit (restrict (rootedDiagram hR L P) leftBase)).whiskerEquivalence
    (leftBaseEquiv (I := L.Index) (J := P.Index)).equivalence).coconePointUniqueUpToIso hc

private def totalIso :
    colimit (restrict (rootedDiagram hR L P) Set.univ) ≅
      (Under.equivalenceOfIsInitial hR).inverse.obj Y := by
  let F := (Under.equivalenceOfIsInitial hR).inverse
  let : (Under.forget R).IsEquivalence := (Under.equivalenceOfIsInitial hR).isEquivalence_functor
  let hc := isColimitOfPreserves F (isColimit_ordinalSumCocone (leftCocone hR L)
    (isColimitOfPreserves (Under.forget R) L.terminalIsColimit) P.terminalIsColimit)
  exact ((colimit.isColimit (restrict (rootedDiagram hR L P) Set.univ)).whiskerEquivalence
    (univEquiv (L.Index ⊕ₗ P.Index)).equivalence).coconePointUniqueUpToIso hc

private theorem baseIso_comm :
    (inclusion (rootedDiagram hR L P) (Set.subset_univ leftBase)).right ≫ (totalIso hR L P).hom.right =
      (baseIso hR L P).hom.right ≫ f := by
  let F := (Under.equivalenceOfIsInitial hR).inverse
  let : (Under.forget R).IsEquivalence := (Under.equivalenceOfIsInitial hR).isEquivalence_functor
  let hr := (colimit.isColimit (restrict (rootedDiagram hR L P) Set.univ)).whiskerEquivalence (univEquiv (L.Index ⊕ₗ P.Index)).equivalence
  let hl := (colimit.isColimit (restrict (rootedDiagram hR L P) leftBase)).whiskerEquivalence
    (leftBaseEquiv (I := L.Index) (J := P.Index)).equivalence
  let hr' := isColimitOfPreserves F (isColimit_ordinalSumCocone (leftCocone hR L)
    (isColimitOfPreserves (Under.forget R) L.terminalIsColimit) P.terminalIsColimit)
  let hl' := isColimitOfPreserves F (isColimitOfPreserves (Under.forget R) L.terminalIsColimit)
  apply (isColimitOfPreserves (Under.forget R) hl).hom_ext
  intro i
  have eqL := congrArg Under.Hom.right
    (IsColimit.comp_coconePointUniqueUpToIso_hom hl hl' i)
  have eqR := congrArg Under.Hom.right
    (IsColimit.comp_coconePointUniqueUpToIso_hom hr hr' (leftVertex i))
  change (colimit.ι (restrict (rootedDiagram hR L P) leftBase) (leftBaseEquiv i)).right ≫ _ = _
  rw [← Category.assoc, ← Under.comp_right, ι_inclusion]
  change (colimit.ι (restrict (rootedDiagram hR L P) Set.univ)
      (univEquiv (L.Index ⊕ₗ P.Index) (leftVertex i))).right ≫
      (totalIso hR L P).hom.right =
    (colimit.ι (restrict (rootedDiagram hR L P) leftBase) (leftBaseEquiv i)).right ≫
      (baseIso hR L P).hom.right ≫ f
  exact eqR.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (fun k ↦ k ≫ f) eqL)).symm

private def rawArrowIso :
    Arrow.mk (inclusion (rootedDiagram hR L P) (Set.subset_univ leftBase)).right ≅ Arrow.mk f :=
  Arrow.isoMk ((Under.forget R).mapIso (baseIso hR L P))
    ((Under.forget R).mapIso (totalIso hR L P)) (baseIso_comm hR L P).symm

private theorem refinement_comm {A : Type w} [PartialOrder A] [WellFoundedLT A]
    {T : CellTree (⊤ : MorphismProperty C) R A} (Q : T.KappaGoodRefinement τ)
    {B E : Set A} (hB : IsLowerSet B) (hE : IsLowerSet E) (hi : B ⊆ E) :
    inclusion Q.tree.diagram (Set.preimage_mono hi) ≫ (Q.lowerIso hE).hom =
      (Q.lowerIso hB).hom ≫ inclusion T.diagram hi := by
  apply colimit.hom_ext
  intro b
  rw [ι_inclusion_assoc, Q.ι_lowerIso_hom, Q.ι_lowerIso_hom_assoc, ι_inclusion]

private def refinementArrowIso {A : Type w} [PartialOrder A] [WellFoundedLT A]
    {T : CellTree (⊤ : MorphismProperty C) R A} (Q : T.KappaGoodRefinement τ)
    {B : Set A} (hB : IsLowerSet B) :
    Arrow.mk (inclusion Q.tree.diagram (Set.subset_univ (Q.vertexEquiv ⁻¹' B))).right ≅
      Arrow.mk (inclusion T.diagram (Set.subset_univ B)).right :=
  Arrow.isoMk ((Under.forget _).mapIso (Q.lowerIso hB))
    ((Under.forget _).mapIso (Q.lowerIso isLowerSet_univ))
    (congrArg Under.Hom.right (refinement_comm Q hB isLowerSet_univ (Set.subset_univ B))).symm

private theorem combinedTree_cells (i : L.Index ⊕ₗ P.Index) :
    cellProperty hR L P i ((combinedTree hR L P).cell i) := by
  unfold combinedTree
  generalize_proofs h
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (step hR L P i)))))).1

private theorem combinedTree_cell_mem (i : L.Index ⊕ₗ P.Index) (hi : i ∉ leftBase) :
    S ((combinedTree hR L P).cell i) := by
  have h := combinedTree_cells hR L P i
  change L.Index ⊕ P.Index at i
  cases i with
  | inl i => exact (hi ⟨i, rfl⟩).elim
  | inr i => exact h.1

variable [S.RespectsIso]

/-- A compact pushout sequence under an arbitrary root and a compact pushout
sequence presenting that root together give an encompassing compact-root tree.
The comparison on the distinguished lower subtree is the original root leg. -/
def compactRootTreePresentation_of_sequences (hCompactR : IsCardinalPresentable R τ) :
    CompactRootTreePresentation S τ (Arrow.mk f) := by
  let T := combinedTree hR L P
  have hSource (i : L.Index ⊕ₗ P.Index) : IsCardinalPresentable (T.cellSource i) τ := by
    have h := combinedTree_cells hR L P i
    change L.Index ⊕ P.Index at i
    cases i <;> exact h.2.1
  have hTarget (i : L.Index ⊕ₗ P.Index) : IsCardinalPresentable (T.cellTarget i) τ := by
    have h := combinedTree_cells hR L P i
    change L.Index ⊕ P.Index at i
    cases i <;> exact h.2.2
  let Q := T.kappaGoodRefinement τ hSource hTarget
  let B : Set Q.Vertex := Q.vertexEquiv ⁻¹' leftBase
  have hB : IsLowerSet B := fun _ _ h ha ↦ leftBase_lower (Q.monotone h) ha
  refine
    { Vertex := Q.Vertex
      root := R
      compactRoot := hCompactR
      tree := Q.tree
      good := Q.good
      base := B
      lower := hB
      cell_mem := ?_
      iso := refinementArrowIso Q leftBase_lower ≪≫ rawArrowIso hR L P }
  intro a ha
  have hcell : S (T.cell (Q.vertexEquiv a)) :=
    combinedTree_cell_mem hR L P (Q.vertexEquiv a) ha
  have he := Q.cell_eq a
  exact (S.cancel_right_of_respectsIso _ (eqToHom (Q.cellTarget_eq a))).1 (by
    rw [he]
    exact (S.cancel_left_of_respectsIso _ _).2 hcell)

end

end HigherToposTheory
