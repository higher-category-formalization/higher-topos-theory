module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedReflexiveCoequalizers

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel.EnrichedReflexiveCoequalizers

namespace HigherToposTheory.EnrichedModel.EnrichedPresentations

set_option backward.isDefEq.respectTransparency false

noncomputable section
universe w u b
variable {V : Type u} [Category.{w} V] [MonoidalCategory V] {X : Type w}

/-- An indexed family of enriched graph generators, with freely chosen endpoints. -/
structure Graph (V : Type u) (X : Type w) where
  Edge : Type w
  src : Edge → X
  tgt : Edge → X
  label : Edge → V

abbrev Graph.sum (G R : Graph V X) : Graph V X where
  Edge := G.Edge ⊕ R.Edge
  src := Sum.elim G.src R.src
  tgt := Sum.elim G.tgt R.tgt
  label := Sum.elim G.label R.label

abbrev Graph.Map (G : Graph V X) {Y : Type b} (E : EnrichedCategory V Y) (k : X → Y) :=
  ∀ e : G.Edge, G.label e ⟶ E.Hom (k (G.src e)) (k (G.tgt e))

/-- The free enrichment universal property includes every function of objects. -/
structure Free (G : Graph V X) where
  enr : EnrichedCategory V X
  edge : G.Map enr id
  extend : ∀ {Y : Type w} {E : EnrichedCategory V Y} {k : X → Y},
    G.Map E k → Over enr E k
  extend_edge : ∀ {Y : Type w} {E : EnrichedCategory V Y} {k : X → Y}
    (a : G.Map E k) (e : G.Edge),
    edge e ≫ (extend a).map (G.src e) (G.tgt e) = a e
  hom_ext : ∀ {Y : Type w} {E : EnrichedCategory V Y} {k : X → Y}
    {a b : Over enr E k},
    (∀ e : G.Edge, edge e ≫ a.map (G.src e) (G.tgt e) =
      edge e ≫ b.map (G.src e) (G.tgt e)) → a = b

variable {G R : Graph V X} (F : Free G) (T : Free (G.sum R))
  (l r : R.Map F.enr id)

def lhs : Over T.enr F.enr id := T.extend (fun
  | .inl e => F.edge e
  | .inr e => l e)

def rhs : Over T.enr F.enr id := T.extend (fun
  | .inl e => F.edge e
  | .inr e => r e)

def sectionMap : Over F.enr T.enr id := F.extend (fun e => T.edge (.inl e))

def _root_.HigherToposTheory.EnrichedModel.EnrichedReflexiveCoequalizers.Over.comp' {Y Z : Type w} {P : EnrichedCategory V X} {Q : EnrichedCategory V Y}
    {E : EnrichedCategory V Z} {j : X → Y} {k : Y → Z}
    (a : Over P Q j) (b : Over Q E k) : Over P E (k ∘ j) where
  map x y := a.map x y ≫ b.map (j x) (j y)
  id x := by rw [← Category.assoc, a.id, b.id]; rfl
  comp x y z := by
    rw [← Category.assoc, a.comp, Category.assoc, b.comp, tensorHom_comp_tensorHom_assoc]
    rfl

def _root_.HigherToposTheory.EnrichedModel.EnrichedReflexiveCoequalizers.Over.identity (P : EnrichedCategory V X) : Over P P id where
  map _ _ := 𝟙 _
  id _ := Category.comp_id _
  comp _ _ _ := by simp

theorem section_lhs (x y : X) :
    (sectionMap F T).map x y ≫ (lhs F T l).map x y = 𝟙 _ := by
  have h : (sectionMap F T).comp' (lhs F T l) = Over.identity F.enr := by
    apply F.hom_ext
    intro e
    change F.edge e ≫ ((sectionMap F T).map _ _ ≫ (lhs F T l).map _ _) = F.edge e ≫ 𝟙 _
    erw [← Category.assoc, show F.edge e ≫ (sectionMap F T).map (G.src e) (G.tgt e) =
      T.edge (.inl e) from F.extend_edge _ e, Category.comp_id]
    exact T.extend_edge _ (.inl e)
  exact congrArg (fun a : Over F.enr F.enr id => a.map x y) h

theorem section_rhs (x y : X) :
    (sectionMap F T).map x y ≫ (rhs F T r).map x y = 𝟙 _ :=
  section_lhs F T r x y

variable [HasCoequalizers V]
  [∀ Z : V, PreservesColimitsOfShape WalkingParallelPair (tensorLeft Z)]
  [∀ Z : V, PreservesColimitsOfShape WalkingParallelPair (tensorRight Z)]

@[instance_reducible] def presented : EnrichedCategory V X :=
  quotient (lhs F T l) (rhs F T r) (sectionMap F T) (section_lhs F T l) (section_rhs F T r)

def generator : G.Map (presented F T l r) id := fun e =>
  F.edge e ≫ π (lhs F T l) (rhs F T r) (G.src e) (G.tgt e)

def projection : Over F.enr (presented F T l r) id :=
  leg (lhs F T l) (rhs F T r) (sectionMap F T) (section_lhs F T l) (section_rhs F T r)

theorem relation (e : R.Edge) :
    l e ≫ (projection F T l r).map (R.src e) (R.tgt e) =
    r e ≫ (projection F T l r).map (R.src e) (R.tgt e) := by
  have h₁ : T.edge (.inr e) ≫ (lhs F T l).map (R.src e) (R.tgt e) = l e :=
    T.extend_edge _ (.inr e)
  have h₂ : T.edge (.inr e) ≫ (rhs F T r).map (R.src e) (R.tgt e) = r e :=
    T.extend_edge _ (.inr e)
  rw [← h₁, ← h₂, Category.assoc, Category.assoc]
  congr 1
  exact coequalizer.condition _ _

variable {Y : Type w} {E : EnrichedCategory V Y} {k : X → Y}
  (a : G.Map E k)
  (ha : ∀ e : R.Edge, l e ≫ (F.extend a).map (R.src e) (R.tgt e) =
    r e ≫ (F.extend a).map (R.src e) (R.tgt e))

omit [HasCoequalizers V]
  [∀ Z : V, PreservesColimitsOfShape WalkingParallelPair (tensorLeft Z)]
  [∀ Z : V, PreservesColimitsOfShape WalkingParallelPair (tensorRight Z)] in
include ha in
theorem extend_coequalizes (x y : X) :
    (lhs F T l).map x y ≫ (F.extend a).map x y =
    (rhs F T r).map x y ≫ (F.extend a).map x y := by
  have h : (lhs F T l).comp' (F.extend a) = (rhs F T r).comp' (F.extend a) := by
    apply T.hom_ext
    intro e
    cases e with
    | inl e =>
      change T.edge (.inl e) ≫ ((lhs F T l).map _ _ ≫ (F.extend a).map _ _) =
        T.edge (.inl e) ≫ ((rhs F T r).map _ _ ≫ (F.extend a).map _ _)
      simp only [← Category.assoc]
      erw [show T.edge (.inl e) ≫ (lhs F T l).map (G.src e) (G.tgt e) = F.edge e
            from T.extend_edge _ (.inl e),
          show T.edge (.inl e) ≫ (rhs F T r).map (G.src e) (G.tgt e) = F.edge e
            from T.extend_edge _ (.inl e)]
    | inr e =>
      change T.edge (.inr e) ≫ ((lhs F T l).map _ _ ≫ (F.extend a).map _ _) =
        T.edge (.inr e) ≫ ((rhs F T r).map _ _ ≫ (F.extend a).map _ _)
      simp only [← Category.assoc]
      erw [show T.edge (.inr e) ≫ (lhs F T l).map (R.src e) (R.tgt e) = l e
            from T.extend_edge _ (.inr e),
          show T.edge (.inr e) ≫ (rhs F T r).map (R.src e) (R.tgt e) = r e
            from T.extend_edge _ (.inr e)]
      exact ha e
  exact congrArg (fun b : Over T.enr E k => b.map x y) h

def descend : Over (presented F T l r) E k :=
  desc (lhs F T l) (rhs F T r) (sectionMap F T) (section_lhs F T l) (section_rhs F T r)
    (F.extend a) (extend_coequalizes F T l r a ha)

theorem generator_descend (e : G.Edge) :
    generator F T l r e ≫ (descend F T l r a ha).map (G.src e) (G.tgt e) = a e := by
  dsimp only [generator, descend]
  rw [Category.assoc, π_desc, F.extend_edge]

theorem generator_ext {m n : Over (presented F T l r) E k}
    (h : ∀ e : G.Edge, generator F T l r e ≫ m.map (G.src e) (G.tgt e) =
      generator F T l r e ≫ n.map (G.src e) (G.tgt e)) : m = n := by
  have h' : (projection F T l r).comp' m = (projection F T l r).comp' n := by
    apply F.hom_ext
    intro e
    change F.edge e ≫ ((projection F T l r).map (G.src e) (G.tgt e) ≫
        m.map (G.src e) (G.tgt e)) =
      F.edge e ≫ ((projection F T l r).map (G.src e) (G.tgt e) ≫
        n.map (G.src e) (G.tgt e))
    simpa only [← Category.assoc, generator, projection, leg] using h e
  cases m
  cases n
  congr
  funext x y
  apply Cofork.IsColimit.hom_ext (qcol (lhs F T l) (rhs F T r) x y)
  exact congrArg (fun b : Over F.enr E k => b.map x y) h'

end

end HigherToposTheory.EnrichedModel.EnrichedPresentations
