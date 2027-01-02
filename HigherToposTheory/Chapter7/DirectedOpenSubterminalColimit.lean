module

public import HigherToposTheory.Chapter5.KappaContinuity
public import HigherToposTheory.Chapter6.SubterminalPresheaves
public import HigherToposTheory.Chapter7.SheafLimits
public import HigherToposTheory.Chapter7.SpaceSheafSubterminalOpens

import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.Filtered
import HigherToposTheory.Chapter5.OrdinaryNerveFiltered
import HigherToposTheory.Chapter6.CechTruncation
import HigherToposTheory.Chapter6.LTopLimits
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.ClosedSubtoposSubterminals
import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import HigherToposTheory.Chapter7.SheafTopos
import HigherToposTheory.Chapter7.ToposFilteredColimits
import all HigherToposTheory.Chapter5.StrictArrowDiagrams
import all HigherToposTheory.Chapter7.SpaceSheafSubterminalOpens

/-!
# The subterminal sheaf of a directed union of open subsets

Let `X` be a small topological space and let `W` be a nonempty directed family of open subsets
of `X`, indexed by a small partially ordered set `J`. The subterminal sheaves of the `W s` form a
filtered diagram in `Shv(X)`. Its colimit is the subterminal sheaf of the union: filtered colimits
in an ∞-topos are left exact, so the colimit is subterminal, and a subterminal sheaf is determined
by the open subsets on which it has a section.

## Main definitions and results

* `openSubterminalDiagram W`: the diagram `N(J) ⟶ Shv(X)`, defined for every monotone family.
  Its value at `s` has a point over `V` exactly when `V ⊆ W s`
  (`nonempty_sheafSections_openSubterminalDiagram_iff`), so it is equivalent to the subterminal
  sheaf of `W s` (`nonempty_iso_openSubterminalDiagram`).
* `openSubterminalDiagram_comp_sheafEvaluation`: the sections over an open subset contained in
  no `W s` form the constant diagram at the empty space.
* `nonempty_iso_colimitConeApex_openSubterminalDiagram`: for a directed family, the cone point of
  every colimit of the diagram is equivalent to the subterminal sheaf of `⨆ s, W s`.
* `exists_isColimitDiagram_openSubterminal_iSup`: the existence statement with all its data.

A functor on sheaves which preserves small filtered colimits therefore preserves directed unions
of open subterminal sheaves. This is used for the necessity of compactness in
`Chapter7/GeometricCompactGlobalSections` and for directed unions under proper direct images in
`Chapter7/GeometricProperConverse`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace Topology
open HigherToposTheory.SpaceSheafSubterminalOpens
open HigherToposTheory.ClosedComplementSubtopos
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory
namespace DirectedOpenSubterminalColimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Subterminal sheaves and their sections -/

section Sections

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- A subterminal sheaf with a section exactly over the open subsets of `U` is equivalent to the
subterminal sheaf of `U`. -/
theorem nonempty_iso_openSubterminal_of_forall_nonempty_iff
    {F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (hF : IsTruncatedObject (-1) F)
    {U : Opens X} (h : ∀ V : Opens X, Nonempty ((sheafSections F V) _⦋0⦌) ↔ V ≤ U) :
    Nonempty (HomotopyCategory.mk F ≅ HomotopyCategory.mk (openSubterminal U)) := by
  have hU : sectionSupport F = U :=
    le_antisymm (sSup_le fun V hV ↦ (h V).1 hV) (le_sSup ((h U).2 le_rfl))
  obtain ⟨e⟩ := nonempty_iso_openSubterminal hF
  rw [hU] at e
  exact ⟨e.symm⟩

/-- An isomorphism in the homotopy category gives an edge. -/
theorem nonempty_edge_of_nonempty_iso {C : SSet.{u}} [C.Quasicategory] {a b : C _⦋0⦌}
    (e : Nonempty (HomotopyCategory.mk a ≅ HomotopyCategory.mk b)) : Nonempty (SSet.Edge a b) :=
  (nonempty_homotopyHom_iff_nonempty_edge a b).1 (e.map Iso.hom)

/-- Edges of a quasicategory compose, up to the choice of a composite. -/
theorem nonempty_edge_trans {C : SSet.{u}} [C.Quasicategory] {a b c : C _⦋0⦌}
    (f : Nonempty (SSet.Edge a b)) (g : Nonempty (SSet.Edge b c)) : Nonempty (SSet.Edge a c) := by
  obtain ⟨f'⟩ := (nonempty_homotopyHom_iff_nonempty_edge a b).2 f
  obtain ⟨g'⟩ := (nonempty_homotopyHom_iff_nonempty_edge b c).2 g
  exact (nonempty_homotopyHom_iff_nonempty_edge a c).1 ⟨f' ≫ g'⟩

end Sections

/-! ### The diagram of a monotone family of open subsets -/

section Diagram

variable {X : Type (u + 1)} [TopologicalSpace X] {J : Type u} [PartialOrder J]

/-- Strict Kan-valued functor `(Opens X)ᵒᵖ × ULift J ⥤ KanCat.{u}` representing the directed
family of open subterminals `s ↦ openSubterminal (W s)` for `W : J →o Opens X`. -/
private def openSubterminalFamilyFunctor (W : J →o Opens X) :
    (Opens X)ᵒᵖ × ULift.{u + 1} J ⥤ KanCat.{u} := by
  classical
  let ptKan : KanCat.{u} := onePointSpace.{u}
  let empKan : KanCat.{u} := presheaves.emptySpace
  let empToPt : empKan.obj ⟶ ptKan.obj :=
    { app := fun _ ↦ ↾fun x ↦ x.elim
      naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro x; exact x.elim }
  let objFn : (Opens X)ᵒᵖ × ULift.{u + 1} J → KanCat.{u} :=
    fun p ↦ if p.1.unop ≤ W p.2.down then ptKan else empKan
  have hSubHom : ∀ {p q : (Opens X)ᵒᵖ × ULift.{u + 1} J} (f : p ⟶ q)
      (u v : objFn p ⟶ objFn q), u = v := by
    intro p q f u v
    apply ObjectProperty.hom_ext
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x
    by_cases hq : q.1.unop ≤ W q.2.down
    · have : Subsingleton ((objFn q).obj.obj m) := by
        dsimp only [objFn]; simp only [hq, ↓reduceIte]
        exact inferInstanceAs (Subsingleton PUnit.{u + 1})
      exact Subsingleton.elim _ _
    · have hp : ¬ p.1.unop ≤ W p.2.down := fun hp ↦
        hq ((leOfHom f.1.unop).trans (hp.trans (W.monotone (ULift.up_le.{u + 1, u}.1 (leOfHom f.2)))))
      have : IsEmpty ((objFn p).obj.obj m) := by
        dsimp only [objFn]; simp only [hp, ↓reduceIte]
        exact inferInstanceAs (IsEmpty PEmpty.{u + 1})
      exact False.elim (IsEmpty.false x)
  exact
    { obj := objFn
      map := fun {p q} f ↦ by
        have h1 : q.1.unop ≤ p.1.unop := leOfHom f.1.unop
        have h2 : p.2.down ≤ q.2.down := ULift.up_le.{u + 1, u}.1 (leOfHom f.2)
        by_cases hp : p.1.unop ≤ W p.2.down
        · have hq : q.1.unop ≤ W q.2.down := h1.trans (hp.trans (W.monotone h2))
          exact eqToHom (by dsimp only [objFn]; simp only [hp, ↓reduceIte]) ≫ 𝟙 ptKan ≫
            eqToHom (by dsimp only [objFn]; simp only [hq, ↓reduceIte])
        · by_cases hq : q.1.unop ≤ W q.2.down
          · exact eqToHom (by dsimp only [objFn]; simp only [hp, ↓reduceIte]) ≫
              ObjectProperty.homMk empToPt ≫
              eqToHom (by dsimp only [objFn]; simp only [hq, ↓reduceIte])
          · exact eqToHom (by dsimp only [objFn]; simp only [hp, ↓reduceIte]) ≫ 𝟙 empKan ≫
              eqToHom (by dsimp only [objFn]; simp only [hq, ↓reduceIte])
      map_id := fun p ↦ hSubHom (𝟙 p) _ _
      map_comp := fun f g ↦ hSubHom (f ≫ g) _ _ }

/-- The family as a map `N(U(X))ᵒᵖ × N(J) ⟶ 𝒮`. -/
private def diagMap (W : J →o Opens X) :
    nerve (Opens X)ᵒᵖ ⊗ nerve (ULift.{u + 1} J) ⟶ spaces.{u} :=
  { app := fun _ ↦ ↾fun p ↦ ordinaryChainSimplex ((p.1.prod' p.2) ⋙ openSubterminalFamilyFunctor W)
    naturality := fun {m n} f ↦ by
      ext ⟨c, σ⟩
      exact ConcreteCategory.congr_hom
        ((ordinaryToSimplicialNerve KanCat.{u}).naturality f)
        ((c.prod' σ) ⋙ openSubterminalFamilyFunctor W) }

/-- The family as a diagram of presheaves. -/
private def diagP (W : J →o Opens X) :
    nerve (ULift.{u + 1} J) ⟶ (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u} :=
  curry (diagMap W)

private theorem diagP_vertex (W : J →o Opens X) (s : J) :
    let D := (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u}).symm
      ((diagP W).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up s)))
    (∀ O ≤ W s, IsFinal spaces.{u} (D.app (op ⦋0⦌) (posetOpVertex O))) ∧
    (∀ O, ¬ O ≤ W s →
      IsEmpty ((spaces.vertexEquiv (D.app (op ⦋0⦌) (posetOpVertex O))).obj _⦋0⦌)) := by
  classical
  intro D
  have hVal (O : Opens X) : D.app (op ⦋0⦌) (posetOpVertex O) =
      spaces.ofKan ((openSubterminalFamilyFunctor W).obj (op O, ULift.up s)) := by
    apply spaces.vertexEquiv.injective
    rw [spaces.vertexEquiv_ofKan]
    dsimp only [D, diagP]
    rw [curry_vertex]
    rfl
  constructor
  · intro O hO
    rw [hVal O]
    dsimp only [openSubterminalFamilyFunctor]
    simp only [hO, ↓reduceIte]
    exact isFinal_onePointSpace
  · intro O hO
    rw [hVal O]
    dsimp only [openSubterminalFamilyFunctor]
    simp only [hO, ↓reduceIte, spaces.vertexEquiv_ofKan]
    exact inferInstanceAs (IsEmpty PEmpty)

private theorem range_diagP_le (W : J →o Opens X) :
    Subcomplex.range (diagP W) ≤ sheavesOfSpace X spaces.{u} := by
  apply range_le_fullSubcategory_of_vertices
  intro v
  obtain ⟨⟨s⟩, rfl⟩ := nerveEquiv.symm.surjective v
  have hmem : (diagP W).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up s)) ∈
      (sheavesOfSpace X spaces.{u}).obj (op ⦋0⦌) := by
    rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u})
      ((diagP W).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up s)))]
    exact (mem_sheavesOfSpace_vertex _).2
      (isSheaf_of_isFinal_of_isEmpty (diagP_vertex W s).1 (diagP_vertex W s).2)
  exact (mem_fullSubcategory_obj_zero (sheafObjects X spaces.{u}) _).1 hmem

/-- **The diagram of open subterminal sheaves.** For a monotone family `W` of open subsets of
`X` indexed by a partially ordered set `J`, the diagram `N(J) ⟶ Shv(X)` whose value at `s` has
the one-point space as sections over the open subsets of `W s` and the empty space as sections
over the others. -/
def openSubterminalDiagram (W : J →o Opens X) :
    nerve (ULift.{u + 1} J) ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
  Subcomplex.lift (diagP W) (range_diagP_le W)

private theorem openSubterminalDiagram_ι (W : J →o Opens X) :
    openSubterminalDiagram W ≫ (sheavesOfSpace X spaces.{u}).ι = diagP W :=
  Subcomplex.lift_ι _ _

private theorem openSubterminalDiagram_vertex (W : J →o Opens X) (s : J) :
    (openSubterminalDiagram W).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up s)) =
      sheafOfDiagram ((functionSpaceVertexEquiv _ spaces.{u}).symm
        ((diagP W).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up s))))
        (isSheaf_of_isFinal_of_isEmpty (diagP_vertex W s).1 (diagP_vertex W s).2) := by
  apply Subtype.ext
  change ((openSubterminalDiagram W ≫ (sheavesOfSpace X spaces.{u}).ι).app (op ⦋0⦌) _) =
    functionSpaceVertexEquiv _ spaces.{u} ((functionSpaceVertexEquiv _ spaces.{u}).symm _)
  rw [openSubterminalDiagram_ι, Equiv.apply_symm_apply]

/-- The values of the diagram are subterminal. -/
theorem isTruncatedObject_openSubterminalDiagram (W : J →o Opens X) (s : J) :
    IsTruncatedObject (-1)
      ((openSubterminalDiagram W).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up s))) := by
  rw [openSubterminalDiagram_vertex]
  refine IsTruncatedObject.of_fullSubcategory
    (isTruncatedObject_functionSpace_of_forall _ fun x ↦ ?_)
  obtain ⟨O, rfl⟩ : ∃ O, posetOpVertex O = x := ⟨(nerveEquiv x).unop, ComposableArrows.ext₀ rfl⟩
  by_cases hO : O ≤ W s
  · exact ((isTruncatedObject_neg_two_iff_isFinal _).2 ((diagP_vertex W s).1 O hO)).mono
      (by decide)
  · let val := (((functionSpaceVertexEquiv _ spaces.{u}).symm
      ((diagP W).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up s)))).app (op ⦋0⦌) (posetOpVertex O))
    let : (spaces.vertexEquiv val).obj.KanComplex := (spaces.vertexEquiv val).property
    have : IsEmpty ((spaces.vertexEquiv val).obj _⦋0⦌) := (diagP_vertex W s).2 O hO
    change IsTruncatedObject (-1) val
    rw [← spaces.ofKan_vertexEquiv val]
    exact (isTruncatedObject_spaces_iff (-1) (spaces.vertexEquiv val).obj).2
      (isHomotopyTruncated_of_isEmpty (by decide))

/-- The value of the diagram at `s` has a section over `V` exactly when `V ⊆ W s`. -/
theorem nonempty_sheafSections_openSubterminalDiagram_iff (W : J →o Opens X) (s : J)
    (V : Opens X) :
    Nonempty ((sheafSections
      ((openSubterminalDiagram W).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up s))) V) _⦋0⦌) ↔
      V ≤ W s := by
  rw [openSubterminalDiagram_vertex, sheafSections, sheafValue, sheafDiagram_sheafOfDiagram]
  constructor
  · intro h
    by_contra hV
    exact ((diagP_vertex W s).2 V hV).false h.some
  · intro hV
    exact nonempty_vertex_of_isFinal_spaces ((diagP_vertex W s).1 V hV)

/-- The value of the diagram at `s` is equivalent to the subterminal sheaf of `W s`. -/
theorem nonempty_iso_openSubterminalDiagram (W : J →o Opens X) (s : J) :
    Nonempty (HomotopyCategory.mk
      ((openSubterminalDiagram W).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up s))) ≅
        HomotopyCategory.mk (openSubterminal (W s))) :=
  nonempty_iso_openSubterminal_of_forall_nonempty_iff (isTruncatedObject_openSubterminalDiagram W s)
    (nonempty_sheafSections_openSubterminalDiagram_iff W s)

/-- If an open subset `U` is contained in no member of the family, then the sections over `U` of
the diagram form the constant diagram at the empty space. -/
theorem openSubterminalDiagram_comp_sheafEvaluation (W : J →o Opens X) {U : Opens X}
    (hU : ∀ s : J, ¬ U ≤ W s) :
    openSubterminalDiagram W ≫ sheafEvaluation spaces.{u} U =
      SSet.const (spaces.ofKan presheaves.emptySpace) := by
  classical
  rw [sheafEvaluation, ← Category.assoc, openSubterminalDiagram_ι]
  dsimp only [diagP]
  rw [comp_evalAtVertex, uncurry_curry]
  ext ⟨n⟩ σ
  induction n using SimplexCategory.rec with | _ n => ?_
  let σ' : (nerve (ULift.{u + 1} J)) _⦋n⦌ := σ
  have hConstEmp : (SSet.const (spaces.ofKan presheaves.emptySpace) : nerve (ULift.{u + 1} J) ⟶ spaces.{u}).app (op ⦋n⦌) σ' =
      ordinaryChainSimplex ((Functor.const (Fin (n + 1))).obj presheaves.emptySpace) := by
    have h0 : (SSet.const (spaces.ofKan presheaves.emptySpace) : nerve (ULift.{u + 1} J) ⟶ spaces.{u}) =
        (stdSimplex.isTerminalObj₀.from (nerve (ULift.{u + 1} J))) ≫
          (SSet.yonedaEquiv.symm (spaces.ofKan presheaves.emptySpace)) := rfl
    rw [h0]
    change (spaces.{u}.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op)
        (spaces.ofKan presheaves.emptySpace) =
      ordinaryChainSimplex ((Functor.const (Fin (n + 1))).obj presheaves.emptySpace)
    have hNat := ConcreteCategory.congr_hom
      ((ordinaryToSimplicialNerve KanCat.{u}).naturality (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op)
      (ComposableArrows.mk₀ presheaves.emptySpace)
    have hEq0 : spaces.ofKan presheaves.emptySpace =
        (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋0⦌)
          (ComposableArrows.mk₀ presheaves.emptySpace) := by
      apply spaces.vertexEquiv.injective; rw [spaces.vertexEquiv_ofKan]; rfl
    rw [hEq0]
    exact (ConcreteCategory.comp_apply _ _ _).symm.trans (hNat.symm.trans
      (congrArg ordinaryChainSimplex (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)))
  change ordinaryChainSimplex ((((Functor.const (Fin (n + 1))).obj (op U)).prod' σ') ⋙ openSubterminalFamilyFunctor W) =
    (SSet.const (spaces.ofKan presheaves.emptySpace) : nerve (ULift.{u + 1} J) ⟶ spaces.{u}).app (op ⦋n⦌) σ'
  rw [hConstEmp]
  refine congrArg ordinaryChainSimplex (CategoryTheory.Functor.ext (fun k ↦ ?_) fun {i j} h ↦ ?_)
  · change (if U ≤ W (σ'.obj k).down then onePointSpace.{u} else presheaves.emptySpace) =
      presheaves.emptySpace
    simp only [hU _, ↓reduceIte]
  · apply ObjectProperty.hom_ext
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x
    have hx : IsEmpty (((((Functor.const (Fin (n + 1))).obj (op U)).prod' σ' ⋙ openSubterminalFamilyFunctor W).obj i).obj.obj m) := by
      change IsEmpty ((if U ≤ W (σ'.obj i).down then onePointSpace.{u} else presheaves.emptySpace).obj.obj m)
      simp only [hU _, ↓reduceIte]
      exact inferInstanceAs (IsEmpty PEmpty)
    exact False.elim (hx.false x)

/-- The nerve of a small partially ordered set, in the universe of `Shv(X)`, is small. -/
theorem small_nerve_ulift (J : Type u) [PartialOrder J] :
    FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} J)) := by
  rintro ⟨n⟩
  induction n using SimplexCategory.rec with | _ n =>
  change Small.{u} (ComposableArrows (ULift.{u + 1} J) n)
  apply small_of_injective (f := fun (σ : ComposableArrows (ULift.{u + 1} J) n)
    (k : Fin (n + 1)) ↦ (σ.obj k).down)
  intro a b h
  exact ComposableArrows.ext (fun k ↦ ULift.ext (congrFun h k)) (by subsingleton)

/-- The nerve of a directed partially ordered set is filtered. -/
theorem isKappaFiltered_nerve_ulift (J : Type u) [PartialOrder J] [CategoryTheory.IsFiltered J] :
    IsKappaFiltered (nerve (ULift.{u + 1} J)) Cardinal.aleph0.{u} := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve J)).Quasicategory :=
    (quasicategory_ulift_iff (nerve J)).2 inferInstance
  have h1 : IsKappaFiltered (nerve J) Cardinal.aleph0.{u} :=
    isFiltered_nerve_iff_ordinary.2 inferInstance
  have h2 : IsKappaFiltered ((SSet.uliftFunctor.{u + 1, u}).obj (nerve J))
      Cardinal.aleph0.{u} :=
    (isKappaFiltered_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff (nerve J)
        Cardinal.aleph0.{u}).2 ((isKappaFiltered_iff_shared _ _).1 h1))
  let eK : (SSet.uliftFunctor.{u + 1, u}).obj (nerve J) ≅ nerve (ULift.{u + 1} J) :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun := fun σ ↦ σ.down ⋙
          (show Monotone (ULift.up : J → ULift.{u + 1} J) from fun _ _ h ↦ h).functor
        invFun := fun σ ↦ ULift.up (σ ⋙
          (show Monotone (ULift.down : ULift.{u + 1} J → J) from fun _ _ h ↦ h).functor)
        left_inv := fun ⟨_⟩ ↦ rfl
        right_inv := fun _ ↦ rfl })
      (fun _ ↦ rfl)
  exact (isKappaFiltered_iff_of_categoricalEquivalence
    (SSet.categoricalEquivalences.of_isIso eK.hom)).1 h2

end Diagram

/-! ### The colimit of a directed family -/

section Colimit

variable {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
  {J : Type u} [PartialOrder J] [IsDirected J (· ≤ ·)] [Nonempty J]

/-- **The subterminal sheaf of a directed union is a filtered colimit.** Let `W` be a nonempty
directed family of open subsets of a small space `X`, indexed by a small partially ordered set.
The cone point of every colimit of `openSubterminalDiagram W` is equivalent to the subterminal
sheaf of `⨆ s, W s`. -/
theorem nonempty_iso_colimitConeApex_openSubterminalDiagram (W : J →o Opens X)
    {q : simplicialRightCone (nerve (ULift.{u + 1} J)) ⟶
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1})}
    (hq_base : simplicialRightConeDiagram.app (nerve (ULift.{u + 1} J)) ≫ q =
      openSubterminalDiagram W) (hq_colim : IsColimitDiagram q) :
    Nonempty (HomotopyCategory.mk (colimitConeApex q) ≅
      HomotopyCategory.mk (openSubterminal (⨆ s, W s))) := by
  let K : SSet.{u + 1} := nerve (ULift.{u + 1} J)
  have hK_small : FunctorToTypes.Small.{u} K := small_nerve_ulift J
  have hK_filt : IsKappaFiltered K Cardinal.aleph0.{u} := isKappaFiltered_nerve_ulift J
  let D (s : J) : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    (openSubterminalDiagram W).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up s))
  have hq_vertex (s : J) : (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌)
      (nerveEquiv.symm (ULift.up s)) = D s := by
    rw [hq_base]
    rfl
  let F := colimitConeApex q
  -- By left exactness of filtered colimits in `Shv(X)`, `F` is `(-1)`-truncated.
  have hF_trunc : IsTruncatedObject (-1) F := by
    have hKu : HigherToposTheory.IsFiltered K := by
      have h := (isKappaFiltered_lift_iff.{u + 1, u, u + 1} K Cardinal.aleph0).2 hK_filt
      rwa [Cardinal.lift_aleph0] at h
    obtain ⟨L_ex⟩ := (IsInfinityTopos.hasLeftExactFilteredColimits
      (isInfinityTopos_sheavesOfSpace X)) K hKu
    have hFinLim : AdmitsFiniteColimits (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).op :=
      IsInfinityTopos.admitsFiniteColimits_op (isInfinityTopos_sheavesOfSpace X)
    refine L_ex.isTruncatedObject_colimitConeApex hFinLim hq_colim fun v ↦ ?_
    obtain ⟨⟨s⟩, rfl⟩ := nerveEquiv.symm.surjective v
    rw [hq_vertex]
    exact isTruncatedObject_openSubterminalDiagram W s
  -- Every stage maps to the colimit.
  have hLeg (s : J) : Nonempty (SSet.Edge (D s) F) := by
    let leg : (Δ[1] : SSet.{u + 1}) ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map
          ((SSet.const (nerveEquiv.symm (ULift.up s)) : (Δ[0] : SSet.{u + 1}) ⟶ K),
            𝟙 (Δ[0] : SSet.{u + 1})) ≫ q
    refine ⟨SSet.Edge.mk (SSet.yonedaEquiv leg) ?_ ?_⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      dsimp only [leg]
      rw [← Category.assoc, ← Category.assoc]
      have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
        apply (cancel_mono (simplicialJoinStdIso.{u + 1} 0 0).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl,
          CosimplicialObject.δ]
        congr 1; ext i : 3; fin_cases i; rfl
      rw [hδ1, simplicialJoinInl_naturality, Category.assoc]
      change SSet.yonedaEquiv (SSet.const (nerveEquiv.symm (ULift.up s)) ≫
        simplicialRightConeDiagram.app K ≫ q) = _
      rw [hq_base, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      dsimp only [leg]
      rw [← Category.assoc, ← Category.assoc]
      have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
        apply (cancel_mono (simplicialJoinStdIso.{u + 1} 0 0).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr,
          CosimplicialObject.δ]
        congr 1; ext i : 3; fin_cases i; rfl
      rw [hδ0, simplicialJoinInr_naturality, Category.id_comp]
      rfl
  -- The colimit maps to the subterminal sheaf of the union.
  have hF_le : Nonempty (SSet.Edge F (openSubterminal (⨆ s, W s))) := by
    refine (nonempty_rightMappingSpace_iff_nonempty_edge _ _).1
      (nonempty_rightMappingSpace_apex_of_isColimitDiagram hq_colim
        (isTruncatedObject_openSubterminal _) fun k ↦ ?_)
    obtain ⟨⟨s⟩, rfl⟩ := nerveEquiv.symm.surjective k
    refine (nonempty_rightMappingSpace_iff_nonempty_edge _ _).2 ?_
    change Nonempty (SSet.Edge ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌)
      (nerveEquiv.symm (ULift.up s))) _)
    rw [hq_vertex]
    exact nonempty_edge_trans
      (nonempty_edge_of_nonempty_iso (nonempty_iso_openSubterminalDiagram W s))
      (nonempty_edge_openSubterminal fun V hV ↦
        isFinal_sheafValue_openSubterminal (hV.trans (le_iSup W s)))
  refine nonempty_iso_openSubterminal_of_forall_nonempty_iff hF_trunc
    fun V ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e⟩ := hF_le
    exact nonempty_sheafSections_openSubterminal_iff.1 (nonempty_sheafSections_of_edge e V h)
  · rw [nonempty_sheafSections_iff_le_support hF_trunc V]
    refine h.trans (iSup_le fun s ↦ ?_)
    obtain ⟨e⟩ := hLeg s
    exact (nonempty_sheafSections_iff_le_support hF_trunc (W s)).1
      (nonempty_sheafSections_of_edge e (W s)
        ((nonempty_sheafSections_openSubterminalDiagram_iff W s (W s)).2 le_rfl))

/-- **Existence form.** For a nonempty directed family `W` of open subsets of a small space,
indexed by a small partially ordered set `J`, there is a colimit diagram in `Shv(X)` indexed by
the nerve of `J`, which is small and filtered, whose value at `s` is equivalent to the subterminal
sheaf of `W s` and whose cone point is equivalent to the subterminal sheaf of `⨆ s, W s`. -/
theorem exists_isColimitDiagram_openSubterminal_iSup (W : J →o Opens X) :
    ∃ (_ : FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} J)))
      (q : simplicialRightCone (nerve (ULift.{u + 1} J)) ⟶
        (sheavesOfSpace X spaces.{u} : SSet.{u + 1})),
      IsKappaFiltered (nerve (ULift.{u + 1} J)) Cardinal.aleph0.{u} ∧
      IsColimitDiagram q ∧
      (∀ s : J, Nonempty (HomotopyCategory.mk
        ((simplicialRightConeDiagram.app (nerve (ULift.{u + 1} J)) ≫ q).app (op ⦋0⦌)
          (nerveEquiv.symm (ULift.up s))) ≅ HomotopyCategory.mk (openSubterminal (W s)))) ∧
      Nonempty (HomotopyCategory.mk (colimitConeApex q) ≅
        HomotopyCategory.mk (openSubterminal (⨆ s, W s))) := by
  have hK_small : FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} J)) := small_nerve_ulift J
  obtain ⟨q, hq_base, hq_colim⟩ :=
    admitsSmallColimitsOfSize_of_isInfinityTopos (isInfinityTopos_sheavesOfSpace X)
      (nerve (ULift.{u + 1} J)) (openSubterminalDiagram W)
  refine ⟨hK_small, q, isKappaFiltered_nerve_ulift J, hq_colim, fun s ↦ ?_,
    nonempty_iso_colimitConeApex_openSubterminalDiagram W hq_base hq_colim⟩
  rw [hq_base]
  exact nonempty_iso_openSubterminalDiagram W s

end Colimit

end

end DirectedOpenSubterminalColimit
end HigherToposTheory
