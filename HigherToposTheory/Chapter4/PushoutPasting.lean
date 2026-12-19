module

public import HigherToposTheory.Chapter1.NerveJoin
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.SimplicialJoinPushouts
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter4.CofinalComposition
public import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA

import HigherToposTheory.Chapter2.StrongInitiality
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.OvercategoryOpposite

/-!
# Pushout and pullback pasting laws in ∞-categories

[HTT Lemma 4.4.2.1, printed pp. 294–295](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=312)
(April 9, 2017) establishes the basic transitivity (pasting) law for pushout squares in an
∞-category, and by duality for pullback squares.

* **Squares, pushouts, and pullbacks (§4.4.2).** We construct the canonical simplicial
  isomorphisms `horn20RightConeIsoSquare : (Λ²₀)▷ ≅ Δ[1] ⊗ Δ[1]` and
  `horn22LeftConeIsoSquare : (Λ²₂)◁ ≅ Δ[1] ⊗ Δ[1]`, and define `IsPushoutSquare σ` and
  `IsPullbackSquare σ` for `σ : Δ[1] ⊗ Δ[1] ⟶ C` via the Book colimit and limit diagram predicates
  `IsColimitDiagram` and `IsLimitDiagram` (Remark 1.2.13.5).
* **Undercategory and trivial-fibration infrastructure.**
  - `isInitial_iff_of_trivialKanFibrations`: every trivial Kan fibration preserves and reflects
    strongly initial vertices (`IsInitial`).
  - `simplicialUndercategoryJoinPointIso` and `isColimitDiagram_iff_trivialKanFibrations_restrict`:
    for `f : K ⋆ Δ[0] ⟶ C` extending `p : K ⟶ C`, `(C_{p/})_{c/} ≅ C_{f/}`, so `f` is a colimit
    diagram iff the undercategory restriction `C_{f/} ⟶ C_{p/}` is a trivial Kan fibration.
  - `isPullback_simplicialUndercategoryChange_of_isPushout`: a pushout square of monomorphisms
    whose ranges cover the target induces a pullback square of Book undercategories.
  - `isColimitDiagram_iff_isLimitDiagram_op`: simplicial opposite exchanges colimit diagrams
    `K ⋆ Δ[0] ⟶ C` with limit diagrams `Δ[0] ⋆ Kᵒᵖ ⟶ Cᵒᵖ`.
* **HTT Lemma 4.4.2.1 (`isPushoutSquare_right_iff_outer_of_left`).** Given `σ : Δ[2] ⊗ Δ[1] ⟶ C`
  in a quasicategory `C`, if the left square `(δ 2 ⊗ₘ 𝟙) ≫ σ` is a pushout, then the right square
  `(δ 0 ⊗ₘ 𝟙) ≫ σ` is a pushout iff the outer square `(δ 1 ⊗ₘ 𝟙) ≫ σ` is a pushout. Following
  Lurie's proof on the full subposets of `Fin 3 × Fin 2`, we form the span of undercategory
  restrictions
  `C_{σ({x,z,x'})/} ←φ— C_{σ({x,y,z,x',y'})/} —ψ→ C_{σ({y,z,y'})/}`.
  (Note two minor typos in the April 9, 2017 print of Lemma 4.4.2.1: the display writes
  `C_{σ({x,y,x'})/}` for the codomain of `ψ` where the text immediately below correctly uses
  `C_{σ({y,z,y'})/}`, and the text writes "left anodyne" where right anodyne is required for
  undercategories.) Both poset inclusions `{x, z, x'} ↪ {x, y, z, x'}` and
  `{y, z, y'} ↪ {x, y, z, x', y'}` are right adjoints (`GaloisConnection`), so they are cofinal
  monomorphisms (by Quillen's Theorem A, Corollary 4.1.3.3) and hence right anodyne
  (Proposition 4.1.1.3(4)).
* **Dual pullback pasting (`isPullbackSquare_left_iff_outer_of_right`).** Passing to the opposite
  quasicategory `C.op` via `prismOpIso` swaps the left and right squares while preserving the outer
  square, yielding the pullback pasting law immediately.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (IsInitial IsFinal isInitial_iff_boundary
  boundaryFirstVertex simplicialJoinAssociator simplicialJoinAssociator_naturality
  simplicialJoinInl_comp_associator simplicialJoinMapInl_comp_associator
  simplicialJoinOpIso simplicialJoinOpIso_inl simplicialJoinOpIso_inr
  joinExtensionsOpIso joinExtensionsOpIso_hom_app_right
  oppositeUnderJoinSimplexIso oppositeUnderJoinSimplexIso_fixed
  stdSimplex_opIso_inv_naturality)
open scoped Simplicial CategoryTheory.Prod MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Private join-associator, nerve, and poset-nerve helpers -/

private abbrev joinAssoc (X Y Z : SSet.{u}) :
    simplicialJoin (simplicialJoin X Y) Z ≅ simplicialJoin X (simplicialJoin Y Z) :=
  simplicialJoinAssociator X Y Z

private theorem joinAssoc_naturality {X X' Y Y' Z Z' : SSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (f ×ₘ g) ×ₘ h) ≫
        (joinAssoc X' Y' Z').hom =
      (joinAssoc X Y Z).hom ≫
        simplicialJoinBifunctor.map (f ×ₘ simplicialJoinBifunctor.map (g ×ₘ h)) :=
  simplicialJoinAssociator_naturality f g h

private theorem inl_joinAssoc (X Y Z : SSet.{u}) :
    simplicialJoinInl (simplicialJoin X Y) Z ≫ (joinAssoc X Y Z).hom =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInl Y Z) :=
  simplicialJoinInl_comp_associator X Y Z

private theorem mapInl_joinAssoc (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInl X Y ×ₘ 𝟙 Z) ≫ (joinAssoc X Y Z).hom =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInr Y Z) :=
  simplicialJoinMapInl_comp_associator X Y Z

private theorem inl_joinAssoc_inv (X Y Z : SSet.{u}) :
    simplicialJoinInl X (simplicialJoin Y Z) ≫ (joinAssoc X Y Z).inv =
      simplicialJoinInl X Y ≫ simplicialJoinInl (simplicialJoin X Y) Z := by
  rw [Iso.comp_inv_eq, Category.assoc, inl_joinAssoc]
  exact ((simplicialJoinInl_naturality (𝟙 X) (simplicialJoinInl Y Z)).trans
    (Category.id_comp _)).symm

private theorem joinMap_id (A B : SSet.{u}) :
    simplicialJoinBifunctor.map (𝟙 A ×ₘ 𝟙 B) = 𝟙 (simplicialJoin A B) :=
  simplicialJoinBifunctor.map_id (A, B)

private theorem joinMap_comp {A A' A'' B B' B'' : SSet.{u}}
    (f₁ : A ⟶ A') (f₂ : A' ⟶ A'') (g₁ : B ⟶ B') (g₂ : B' ⟶ B'') :
    simplicialJoinBifunctor.map (f₁ ×ₘ g₁) ≫ simplicialJoinBifunctor.map (f₂ ×ₘ g₂) =
      simplicialJoinBifunctor.map ((f₁ ≫ f₂) ×ₘ (g₁ ≫ g₂)) := by
  rw [← Functor.map_comp]; rfl

private theorem nerveMap_comp' {C D E : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    (F : C ⥤ D) (G : D ⥤ E) :
    nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) := by
  ext d x; rfl

private theorem nerveMap_id' {C : Type u} [Category.{u} C] :
    nerveMap (𝟭 C) = 𝟙 (nerve C) := by
  ext d x; rfl

private theorem nerveJoinIso_inl' (C D : Type u) [Category.{u} C] [Category.{u} D] :
    simplicialJoinInl (nerve C) (nerve D) ≫ (nerveJoinIso C D).inv =
      nerveMap (Join.inclLeft C D) :=
  LeanFormalizations.Quasicategories.nerveJoinIso_inl C D

private theorem nerveJoinIso_inr' (C D : Type u) [Category.{u} C] [Category.{u} D] :
    simplicialJoinInr (nerve C) (nerve D) ≫ (nerveJoinIso C D).inv =
      nerveMap (Join.inclRight C D) :=
  LeanFormalizations.Quasicategories.nerveJoinIso_inr C D

/-- Two simplicial maps into the nerve of a partial order are equal iff they agree on vertices. -/
private theorem nerve_poset_hom_ext {X : SSet.{u}} {P : Type u} [PartialOrder P]
    {f g : X ⟶ nerve P} (h0 : ∀ x : X _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  ext d x k
  let ι : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop k
  have hf := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
    (ConcreteCategory.congr_hom (f.naturality ι.op) x)
  have hg := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
    (ConcreteCategory.congr_hom (g.naturality ι.op) x)
  have h0' := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0) (h0 (X.map ι.op x))
  exact hf.symm.trans (h0'.trans hg)

/-- Two simplicial maps from a join into the nerve of a partial order are equal iff their
restrictions to both join summands agree on vertices. -/
private theorem nerve_poset_join_hom_ext {K L : SSet.{u}} {P : Type u} [PartialOrder P]
    {f g : simplicialJoin K L ⟶ nerve P}
    (hL : ∀ x : K _⦋0⦌, (simplicialJoinInl K L ≫ f).app (op ⦋0⦌) x =
      (simplicialJoinInl K L ≫ g).app (op ⦋0⦌) x)
    (hR : ∀ y : L _⦋0⦌, (simplicialJoinInr K L ≫ f).app (op ⦋0⦌) y =
      (simplicialJoinInr K L ≫ g).app (op ⦋0⦌) y) : f = g := by
  apply nerve_poset_hom_ext
  intro z
  rcases simplicialJoin_vertex_mem_range K L z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact hL x
  · exact hR y

/-! ### Trivial Kan fibrations and strongly initial vertices -/

/-- A trivial Kan fibration preserves and reflects strongly initial vertices. -/
theorem isInitial_iff_of_trivialKanFibrations {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) (x : X _⦋0⦌) :
    IsInitial X x ↔ IsInitial Y (f.app (op ⦋0⦌) x) := by
  have hrlp : (monomorphisms SSet.{u}).rlp f := by
    rw [SSet.rlp_monomorphisms]
    exact hf
  constructor
  · intro hx
    apply isInitial_iff_boundary.2
    intro n g hg
    let v₀ : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) := SSet.const (boundaryFirstVertex n)
    have hv₀_mono : Mono v₀ := by
      rw [NatTrans.mono_iff_mono_app]
      intro d
      rw [mono_iff_injective]
      intro a b _
      apply stdSimplex.ext
      intro k
      exact Subsingleton.elim (α := Fin 1) _ _
    have sq : CommSq (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) v₀ f g := ⟨by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
        SSet.yonedaEquiv_const]
      exact hg.symm⟩
    have : HasLiftingProperty v₀ f := hrlp v₀ (monomorphisms.infer_property v₀)
    obtain ⟨⟨g', hg'l, hg'r⟩⟩ := HasLiftingProperty.sq_hasLift sq
    have hg'0 : g'.app (op ⦋0⦌) (boundaryFirstVertex n) = x := by
      have h := congrArg SSet.yonedaEquiv hg'l
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
      exact h
    obtain ⟨h, hh⟩ := (isInitial_iff_boundary.1 hx) n g' hg'0
    exact ⟨h ≫ f, by rw [← Category.assoc, hh, hg'r]⟩
  · intro hy
    apply isInitial_iff_boundary.2
    intro n g hg
    have hg' : (g ≫ f).app (op ⦋0⦌) (boundaryFirstVertex n) = f.app (op ⦋0⦌) x :=
      congrArg (f.app (op ⦋0⦌)) hg
    obtain ⟨h, hh⟩ := (isInitial_iff_boundary.1 hy) n (g ≫ f) hg'
    have sq : CommSq g (boundary (n + 1)).ι f h := ⟨hh.symm⟩
    have : HasLiftingProperty (boundary (n + 1)).ι f :=
      hrlp _ (monomorphisms.infer_property _)
    obtain ⟨⟨l, hl, _⟩⟩ := HasLiftingProperty.sq_hasLift sq
    exact ⟨l, hl⟩

/-! ### Undercategories of right cones and pushouts of diagrams -/

private theorem const_vertexEquiv_symm_homEquiv {K C : SSet.{u}}
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    (simplicialUndercategoryHomEquiv (simplicialJoinInl K Δ[0] ≫ f) Δ[0]
      (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm
        ⟨f, rfl⟩))).val = f := by
  have hcf_eq :
      (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm
        ⟨f, rfl⟩) :
        (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ f)) =
        (simplicialUndercategoryHomEquiv (simplicialJoinInl K Δ[0] ≫ f) Δ[0]).symm ⟨f, rfl⟩ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    exact simplicialUndercategoryVertexEquiv_symm_apply _ ⟨f, rfl⟩
  rw [hcf_eq, Equiv.apply_symm_apply]

private def simplicialUndercategoryJoinPointHomEquiv {K C : SSet.{u}}
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (T : SSet.{u}) :
    (T ⟶ simplicialUndercategory f) ≃
      (T ⟶ simplicialUndercategory
        (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm
          ⟨f, rfl⟩) :
          (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ f))) :=
  let p := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f
  let cf : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p :=
    SSet.const ((simplicialUndercategoryVertexEquiv p).symm ⟨f, rfl⟩)
  have hcf : (simplicialUndercategoryHomEquiv p Δ[0] cf).val = f :=
    const_vertexEquiv_symm_homEquiv f
  (simplicialUndercategoryHomEquiv f T).trans
    { toFun := fun ⟨g, hg⟩ ↦
        let g' : simplicialJoin K (simplicialJoin (Δ[0] : SSet.{u}) T) ⟶ C :=
          (joinAssoc K Δ[0] T).inv ≫ g
        have hg'_K : simplicialJoinInl K (simplicialJoin Δ[0] T) ≫ g' = p := by
          dsimp only [g', p]
          rw [← Category.assoc, inl_joinAssoc_inv, Category.assoc, hg]
        let m : simplicialJoin Δ[0] T ⟶ simplicialUndercategory p :=
          (simplicialUndercategoryHomEquiv p (simplicialJoin Δ[0] T)).symm ⟨g', hg'_K⟩
        have hm : simplicialJoinInl Δ[0] T ≫ m = cf := by
          apply (simplicialUndercategoryHomEquiv p Δ[0]).injective
          apply Subtype.ext
          rw [simplicialUndercategoryHomEquiv_naturality]
          dsimp only [m]
          rw [Equiv.apply_symm_apply, hcf]
          dsimp only [g']
          rw [← Category.assoc, ← inl_joinAssoc, Category.assoc, Category.assoc,
            Iso.hom_inv_id_assoc, hg]
        (simplicialUndercategoryHomEquiv cf T).symm ⟨m, hm⟩
      invFun := fun u ↦
        let m := (simplicialUndercategoryHomEquiv cf T u).val
        let g' := (simplicialUndercategoryHomEquiv p (simplicialJoin Δ[0] T) m).val
        ⟨(joinAssoc K Δ[0] T).hom ≫ g', by
          rw [← Category.assoc, inl_joinAssoc]
          have h1 := simplicialUndercategoryHomEquiv_naturality p (simplicialJoinInl Δ[0] T) m
          rw [(simplicialUndercategoryHomEquiv cf T u).property, hcf] at h1
          exact h1.symm⟩
      left_inv := fun ⟨g, hg⟩ ↦ by
        apply Subtype.ext
        simp only [Equiv.apply_symm_apply, Iso.hom_inv_id_assoc]
      right_inv := fun u ↦ by
        apply (simplicialUndercategoryHomEquiv cf T).injective
        apply Subtype.ext
        rw [Equiv.apply_symm_apply]
        apply (simplicialUndercategoryHomEquiv p (simplicialJoin Δ[0] T)).injective
        apply Subtype.ext
        rw [Equiv.apply_symm_apply]
        simp only [Iso.inv_hom_id_assoc] }

private theorem simplicialUndercategoryJoinPointHomEquiv_apply {K C : SSet.{u}}
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) {T : SSet.{u}}
    (x : T ⟶ simplicialUndercategory f) :
    (simplicialUndercategoryHomEquiv
        (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm
          ⟨f, rfl⟩) :
          (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ f))
        T (simplicialUndercategoryJoinPointHomEquiv f T x)).val =
      (simplicialUndercategoryHomEquiv (simplicialJoinInl K Δ[0] ≫ f) (simplicialJoin Δ[0] T)).symm
        ⟨(joinAssoc K Δ[0] T).inv ≫ (simplicialUndercategoryHomEquiv f T x).val, by
          rw [← Category.assoc, inl_joinAssoc_inv, Category.assoc,
            (simplicialUndercategoryHomEquiv f T x).property]⟩ := by
  dsimp only [simplicialUndercategoryJoinPointHomEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [Equiv.apply_symm_apply]

private theorem simplicialUndercategoryJoinPointHomEquiv_naturality {K C : SSet.{u}}
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) {T₁ T₂ : SSet.{u}} (α : T₂ ⟶ T₁)
    (x : T₁ ⟶ simplicialUndercategory f) :
    simplicialUndercategoryJoinPointHomEquiv f T₂ (α ≫ x) =
      α ≫ simplicialUndercategoryJoinPointHomEquiv f T₁ x := by
  let p := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f
  let cf : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p :=
    SSet.const ((simplicialUndercategoryVertexEquiv p).symm ⟨f, rfl⟩)
  apply (simplicialUndercategoryHomEquiv cf T₂).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_naturality,
    simplicialUndercategoryJoinPointHomEquiv_apply,
    simplicialUndercategoryJoinPointHomEquiv_apply]
  apply (simplicialUndercategoryHomEquiv p (simplicialJoin Δ[0] T₂)).injective
  apply Subtype.ext
  dsimp only [p]
  rw [Equiv.apply_symm_apply]
  dsimp only
  rw [simplicialUndercategoryHomEquiv_naturality, simplicialUndercategoryHomEquiv_naturality,
    Equiv.apply_symm_apply]
  dsimp only
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  rw [Iso.inv_comp_eq, ← Category.assoc, ← joinAssoc_naturality (𝟙 K) (𝟙 Δ[0]) α,
    joinMap_id, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- For a right-cone diagram `f : K ⋆ Δ[0] ⟶ C` extending `p : K ⟶ C`, the Book undercategory
`C_{f/}` is isomorphic to `(C_{p/})_{c/}` where `c` is the vertex of `C_{p/}` classified by `f`. -/
def simplicialUndercategoryJoinPointIso {K C : SSet.{u}}
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialUndercategory f ≅
      simplicialUndercategory
        (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm
          ⟨f, rfl⟩) :
          (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ f)) := by
  refine NatIso.ofComponents (fun d ↦ Equiv.toIso (SSet.yonedaEquiv.symm.trans
    ((simplicialUndercategoryJoinPointHomEquiv f Δ[d.unop.len]).trans SSet.yonedaEquiv))) ?_
  intro d₁ d₂ α
  ext x
  let p := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f
  let cf : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p :=
    SSet.const ((simplicialUndercategoryVertexEquiv p).symm ⟨f, rfl⟩)
  change SSet.yonedaEquiv (simplicialUndercategoryJoinPointHomEquiv f Δ[d₂.unop.len]
      (SSet.yonedaEquiv.symm ((simplicialUndercategory f).map α x))) =
    (simplicialUndercategory cf).map α
      (SSet.yonedaEquiv (simplicialUndercategoryJoinPointHomEquiv f Δ[d₁.unop.len]
        (SSet.yonedaEquiv.symm x)))
  have hmap1 : SSet.yonedaEquiv.symm ((simplicialUndercategory f).map α x) =
      stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm x := by
    apply SSet.yonedaEquiv.injective
    have h := SSet.yonedaEquiv_naturality α.unop (SSet.yonedaEquiv.symm x)
    rw [Quiver.Hom.op_unop] at h
    simpa only [Equiv.apply_symm_apply] using h
  have hmap2 : (simplicialUndercategory cf).map α
      (SSet.yonedaEquiv (simplicialUndercategoryJoinPointHomEquiv f Δ[d₁.unop.len]
        (SSet.yonedaEquiv.symm x))) =
      SSet.yonedaEquiv (stdSimplex.map α.unop ≫
        simplicialUndercategoryJoinPointHomEquiv f Δ[d₁.unop.len] (SSet.yonedaEquiv.symm x)) := by
    have h := SSet.yonedaEquiv_naturality α.unop
      (simplicialUndercategoryJoinPointHomEquiv f Δ[d₁.unop.len] (SSet.yonedaEquiv.symm x))
    rwa [Quiver.Hom.op_unop] at h
  rw [hmap1, hmap2, simplicialUndercategoryJoinPointHomEquiv_naturality]

/-- Under `simplicialUndercategoryJoinPointIso`, the projection `(C_{p/})_{c/} ⟶ C_{p/}` agrees
with the undercategory restriction `C_{f/} ⟶ C_{p/}`. -/
theorem simplicialUndercategoryJoinPointIso_hom_projection {K C : SSet.{u}}
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    (simplicialUndercategoryJoinPointIso f).hom ≫
        simplicialUndercategoryProjection
          (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm
            ⟨f, rfl⟩) :
            (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ f)) =
      simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ f) f
        (simplicialJoinInl K Δ[0]) (𝟙 C) (by simp) := by
  let p := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨f, rfl⟩
  let cf : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p := SSet.const c
  ext d x
  obtain ⟨⟨n⟩⟩ := d
  let x' : Δ[n] ⟶ simplicialUndercategory f := SSet.yonedaEquiv.symm x
  have hlhs : ((simplicialUndercategoryJoinPointIso f).hom ≫
      simplicialUndercategoryProjection cf).app (op ⦋n⦌) x =
      SSet.yonedaEquiv (x' ≫ (simplicialUndercategoryJoinPointIso f).hom ≫
        simplicialUndercategoryProjection cf) := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hrhs : (simplicialUndercategoryChange (r := p) f
      (simplicialJoinInl K Δ[0]) (𝟙 C) (by simp [p])).app (op ⦋n⦌) x =
      SSet.yonedaEquiv (x' ≫ simplicialUndercategoryChange (r := p) f
        (simplicialJoinInl K Δ[0]) (𝟙 C) (by simp [p])) := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change ((simplicialUndercategoryJoinPointIso f).hom ≫
      simplicialUndercategoryProjection cf).app (op ⦋n⦌) x =
    (simplicialUndercategoryChange (r := p) f
      (simplicialJoinInl K Δ[0]) (𝟙 C) (by simp [p])).app (op ⦋n⦌) x
  rw [hlhs, hrhs]
  apply congrArg SSet.yonedaEquiv
  apply (simplicialUndercategoryHomEquiv p Δ[n]).injective
  apply Subtype.ext
  rw [← Category.assoc, simplicialUndercategoryProjection_homEquiv,
    simplicialUndercategoryHomEquiv_naturality, simplicialUndercategoryHomEquiv_change,
    Category.comp_id]
  have hhom : (simplicialUndercategoryHomEquiv cf Δ[n]
      (x' ≫ (simplicialUndercategoryJoinPointIso f).hom)).val =
      (simplicialUndercategoryHomEquiv p (simplicialJoin Δ[0] Δ[n])).symm
        ⟨(joinAssoc K Δ[0] Δ[n]).inv ≫
          (simplicialUndercategoryHomEquiv f Δ[n] x').val, by
            rw [← Category.assoc, inl_joinAssoc_inv, Category.assoc,
              (simplicialUndercategoryHomEquiv f Δ[n] x').property]⟩ := by
    have hx' : x' ≫ (simplicialUndercategoryJoinPointIso f).hom =
        simplicialUndercategoryJoinPointHomEquiv f Δ[n] x' := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    rw [hx', simplicialUndercategoryJoinPointHomEquiv_apply]
  rw [hhom, Equiv.apply_symm_apply, ← Category.assoc, ← mapInl_joinAssoc,
    Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]

private theorem trivialKanFibrations_arrow_iso {X Y X' Y' : SSet.{u}}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (e : Arrow.mk f ≅ Arrow.mk g) :
    trivialKanFibrations f ↔ trivialKanFibrations g :=
  MorphismProperty.arrow_mk_iso_iff (P := (trivialKanFibrations : MorphismProperty SSet.{u})) e

private theorem trivialKanFibrations_of_isPullback {P X Y Z : SSet.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (hf : trivialKanFibrations f) :
    trivialKanFibrations snd :=
  MorphismProperty.of_isPullback (P := (trivialKanFibrations : MorphismProperty SSet.{u})) h hf

private theorem trivialKanFibrations_undercategoryChange_eq {K K' C : SSet.{u}}
    {p p' : K ⟶ C} {r r' : K' ⟶ C} (hp : p = p') (hr : r = r')
    (i : K' ⟶ K) (h : i ≫ p ≫ 𝟙 C = r) (h' : i ≫ p' ≫ 𝟙 C = r') :
    trivialKanFibrations (simplicialUndercategoryChange (r := r) p i (𝟙 C) h) ↔
      trivialKanFibrations (simplicialUndercategoryChange (r := r') p' i (𝟙 C) h') := by
  subst hp; subst hr; rfl

private theorem isInfinityColimit_eq_diagram {K C : SSet.{u}} {p q : K ⟶ C} (h : p = q)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (hp : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f = p)
    (hq : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f = q) :
    IsInitial (simplicialUndercategory p) ((simplicialUndercategoryVertexEquiv p).symm ⟨f, hp⟩) ↔
      IsInitial (simplicialUndercategory q) ((simplicialUndercategoryVertexEquiv q).symm ⟨f, hq⟩) := by
  subst h; rfl

/-- A right-cone diagram `f : K ⋆ Δ[0] ⟶ C` is a colimit diagram (`IsColimitDiagram f`) if and
only if the undercategory restriction `C_{f/} ⟶ C_{(inl ≫ f)/}` is a trivial Kan fibration. -/
theorem isColimitDiagram_iff_trivialKanFibrations_restrict {K C : SSet.{u}}
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram f ↔
      trivialKanFibrations (simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ f) f
        (simplicialJoinInl K Δ[0]) (𝟙 C) (by simp)) := by
  rw [IsColimitDiagram, isInfinityColimit_iff_trivialKanFibrations]
  let e : Arrow.mk (simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ f) f
      (simplicialJoinInl K Δ[0]) (𝟙 C) (by simp)) ≅
      Arrow.mk (simplicialUndercategoryProjection
        (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm
          ⟨f, rfl⟩) :
          (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ f))) :=
    Arrow.isoMk (simplicialUndercategoryJoinPointIso f)
      (Iso.refl (simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ f))) (by
        simp only [Arrow.mk_hom, Iso.refl_hom]
        exact (simplicialUndercategoryJoinPointIso_hom_projection f).trans (Category.comp_id _).symm)
  exact (trivialKanFibrations_arrow_iso e).symm

private theorem terminalAugmentation_mem_range_union {K L P : SSet.{u}}
    {a : K ⟶ P} {b : L ⟶ P}
    (hsup : SSet.Subcomplex.range a ⊔ SSet.Subcomplex.range b = ⊤)
    (b₁ : AugmentedSimplexCategoryᵒᵖ)
    (z : (LeanFormalizations.Quasicategories.terminalAugmentation.obj P).obj b₁) :
    z ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map a).app b₁) ∨
      z ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map b).app b₁) := by
  obtain ⟨b₁'⟩ := b₁
  cases b₁' with
  | star =>
    left
    exact ⟨PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩
  | of m =>
    have hm : z ∈ (SSet.Subcomplex.range a ⊔ SSet.Subcomplex.range b).obj (op m) := by
      rw [hsup]; trivial
    exact hm

private theorem terminalAugmentation_mem_range_inter {A K L P : SSet.{u}}
    {i : A ⟶ K} {a : K ⟶ P} {b : L ⟶ P}
    (hinf : SSet.Subcomplex.range a ⊓ SSet.Subcomplex.range b = SSet.Subcomplex.range (i ≫ a))
    (b₁ : AugmentedSimplexCategoryᵒᵖ)
    (z : (LeanFormalizations.Quasicategories.terminalAugmentation.obj P).obj b₁) :
    (z ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map a).app b₁) ∧
      z ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map b).app b₁)) ↔
      z ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map (i ≫ a)).app b₁) := by
  obtain ⟨b₁'⟩ := b₁
  cases b₁' with
  | star =>
    exact ⟨fun _ ↦ ⟨PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩,
      fun _ ↦ ⟨⟨PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩,
        ⟨PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩⟩⟩
  | of m =>
    change z ∈ (SSet.Subcomplex.range a ⊓ SSet.Subcomplex.range b).obj (op m) ↔ _
    rw [hinf]
    rfl

/-- Joining on the right with `T` preserves pushout squares of monomorphisms whose images cover
the target. -/
theorem isPushout_simplicialJoin_whiskerRight {A K L P : SSet.{u}}
    {i : A ⟶ K} {j : A ⟶ L} {a : K ⟶ P} {b : L ⟶ P}
    [Mono a] [Mono b] [Mono (i ≫ a)] (w : CommSq i j a b)
    (hsup : SSet.Subcomplex.range a ⊔ SSet.Subcomplex.range b = ⊤)
    (hinf : SSet.Subcomplex.range a ⊓ SSet.Subcomplex.range b = SSet.Subcomplex.range (i ≫ a))
    (T : SSet.{u}) :
    IsPushout
      (simplicialJoinBifunctor.map (i ×ₘ 𝟙 T))
      (simplicialJoinBifunctor.map (j ×ₘ 𝟙 T))
      (simplicialJoinBifunctor.map (a ×ₘ 𝟙 T))
      (simplicialJoinBifunctor.map (b ×ₘ 𝟙 T)) := by
  let ia := simplicialJoinBifunctor.map ((i ≫ a) ×ₘ 𝟙 T)
  let ma := simplicialJoinBifunctor.map (a ×ₘ 𝟙 T)
  let mb := simplicialJoinBifunctor.map (b ×ₘ 𝟙 T)
  let mi := simplicialJoinBifunctor.map (i ×ₘ 𝟙 T)
  let mj := simplicialJoinBifunctor.map (j ×ₘ 𝟙 T)
  have h1 : mi ≫ ma = ia := by
    dsimp only [mi, ma, ia]; rw [joinMap_comp, Category.id_comp]
  have h2 : mj ≫ mb = ia := by
    dsimp only [mj, mb, ia]; rw [joinMap_comp, w.w, Category.id_comp]
  have : Mono ma := simplicialJoin_map_mono a (𝟙 T)
  have : Mono mb := simplicialJoin_map_mono b (𝟙 T)
  have : Mono (mi ≫ ma) := by rw [h1]; exact simplicialJoin_map_mono (i ≫ a) (𝟙 T)
  have hid : ∀ (d : AugmentedSimplexCategoryᵒᵖ)
      (t : (LeanFormalizations.Quasicategories.terminalAugmentation.obj T).obj d),
      t ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map (𝟙 T)).app d) :=
    fun d t ↦ ⟨t, by rw [CategoryTheory.Functor.map_id]; rfl⟩
  have hsup' : SSet.Subcomplex.range ma ⊔ SSet.Subcomplex.range mb = ⊤ := by
    ext d z
    constructor
    · intro _; trivial
    · intro _
      obtain ⟨⟨k, p⟩, rfl⟩ :=
        (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv P T d).surjective z
      change _ ∈ Set.range ((LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (a ×ₘ 𝟙 T)).app d) ∨
        _ ∈ Set.range ((LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (b ×ₘ 𝟙 T)).app d)
      simp only [LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff]
      rcases terminalAugmentation_mem_range_union hsup _ p.1 with hma | hmb
      · exact Or.inl ⟨hma, hid _ p.2⟩
      · exact Or.inr ⟨hmb, hid _ p.2⟩
  have hinf' : SSet.Subcomplex.range ma ⊓ SSet.Subcomplex.range mb =
      SSet.Subcomplex.range (mi ≫ ma) := by
    rw [h1]
    ext d z
    obtain ⟨⟨k, p⟩, rfl⟩ :=
      (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv P T d).surjective z
    change (_ ∈ Set.range ((LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (a ×ₘ 𝟙 T)).app d) ∧
        _ ∈ Set.range ((LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (b ×ₘ 𝟙 T)).app d)) ↔
      _ ∈ Set.range ((LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          ((i ≫ a) ×ₘ 𝟙 T)).app d)
    simp only [LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff]
    have hmem := terminalAugmentation_mem_range_inter hinf _ p.1
    exact ⟨fun ⟨⟨ha, ht⟩, ⟨hb, _⟩⟩ ↦ ⟨hmem.1 ⟨ha, hb⟩, ht⟩,
      fun ⟨hab, ht⟩ ↦ let ⟨ha, hb⟩ := hmem.2 hab; ⟨⟨ha, ht⟩, ⟨hb, ht⟩⟩⟩
  let sq : SSet.Subcomplex.BicartSq (SSet.Subcomplex.range (mi ≫ ma))
      (SSet.Subcomplex.range ma) (SSet.Subcomplex.range mb) ⊤ := ⟨hsup', hinf'⟩
  refine sq.isPushout.of_iso' (asIso (SSet.Subcomplex.toRange (mi ≫ ma)))
    (asIso (SSet.Subcomplex.toRange ma)) (asIso (SSet.Subcomplex.toRange mb))
    (SSet.Subcomplex.topIso _).symm ?_ ?_ ?_ ?_
  · apply (cancel_mono (SSet.Subcomplex.range ma).ι).1
    simp [Category.assoc]
    rfl
  · apply (cancel_mono (SSet.Subcomplex.range mb).ι).1
    simpa [Category.assoc] using h1.trans h2.symm
  · apply (cancel_mono (SSet.Subcomplex.topIso _).hom).1
    simp only [asIso_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact SSet.Subcomplex.toRange_ι ma
  · apply (cancel_mono (SSet.Subcomplex.topIso _).hom).1
    simp only [asIso_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact SSet.Subcomplex.toRange_ι mb

/-- A pushout square of monomorphisms covering the target induces a pullback square of Book
undercategories. -/
theorem isPullback_simplicialUndercategoryChange_of_isPushout {A K L P C : SSet.{u}}
    {i : A ⟶ K} {j : A ⟶ L} {a : K ⟶ P} {b : L ⟶ P}
    [Mono a] [Mono b] [Mono (i ≫ a)] (w : CommSq i j a b)
    (hsup : SSet.Subcomplex.range a ⊔ SSet.Subcomplex.range b = ⊤)
    (hinf : SSet.Subcomplex.range a ⊓ SSet.Subcomplex.range b = SSet.Subcomplex.range (i ≫ a))
    (p : P ⟶ C) :
    IsPullback
      (simplicialUndercategoryChange (r := a ≫ p) p a (𝟙 C) (by simp))
      (simplicialUndercategoryChange (r := b ≫ p) p b (𝟙 C) (by simp))
      (simplicialUndercategoryChange (r := (i ≫ a) ≫ p) (a ≫ p) i (𝟙 C) (by simp))
      (simplicialUndercategoryChange (r := (i ≫ a) ≫ p) (b ≫ p) j (𝟙 C) (by
        simp [w.w])) := by
  let fL := simplicialUndercategoryChange (r := a ≫ p) p a (𝟙 C) (by simp)
  let fR := simplicialUndercategoryChange (r := b ≫ p) p b (𝟙 C) (by simp)
  let gL := simplicialUndercategoryChange (r := (i ≫ a) ≫ p) (a ≫ p) i (𝟙 C) (by simp)
  let gR := simplicialUndercategoryChange (r := (i ≫ a) ≫ p) (b ≫ p) j (𝟙 C) (by simp [w.w])
  have hcomm : fL ≫ gL = fR ≫ gR := by
    apply Yoneda.fullyFaithful.map_injective
    ext T x
    change (x ≫ fL) ≫ gL = (x ≫ fR) ≫ gR
    apply (simplicialUndercategoryHomEquiv ((i ≫ a) ≫ p) T.unop).injective
    apply Subtype.ext
    simp only [gL, gR, fL, fR, simplicialUndercategoryHomEquiv_change, Category.comp_id,
      ← Category.assoc, joinMap_comp, w.w]
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk fL fR hcomm) fun s ↦ ?_)
  let T := s.pt
  let po := isPushout_simplicialJoin_whiskerRight w hsup hinf T
  let eL := simplicialUndercategoryHomEquiv (a ≫ p) T s.fst
  let eR := simplicialUndercategoryHomEquiv (b ≫ p) T s.snd
  have hagree : simplicialJoinBifunctor.map (i ×ₘ 𝟙 T) ≫ eL.val =
      simplicialJoinBifunctor.map (j ×ₘ 𝟙 T) ≫ eR.val := by
    have h := congrArg (fun u ↦ (simplicialUndercategoryHomEquiv ((i ≫ a) ≫ p) T u).val) s.condition
    simpa only [gL, gR, simplicialUndercategoryHomEquiv_change, Category.comp_id] using h
  let extMap : simplicialJoin P T ⟶ C := po.desc eL.val eR.val hagree
  have hextP : simplicialJoinInl P T ≫ extMap = p := by
    have po₀ : IsPushout i j a b := by
      let sq : SSet.Subcomplex.BicartSq (SSet.Subcomplex.range (i ≫ a))
          (SSet.Subcomplex.range a) (SSet.Subcomplex.range b) ⊤ := ⟨hsup, hinf⟩
      refine sq.isPushout.of_iso' (asIso (SSet.Subcomplex.toRange (i ≫ a)))
        (asIso (SSet.Subcomplex.toRange a)) (asIso (SSet.Subcomplex.toRange b))
        (SSet.Subcomplex.topIso _).symm ?_ ?_ ?_ ?_
      · apply (cancel_mono (SSet.Subcomplex.range a).ι).1; simp [Category.assoc]
      · apply (cancel_mono (SSet.Subcomplex.range b).ι).1; simpa [Category.assoc] using w.w
      · apply (cancel_mono (SSet.Subcomplex.topIso _).hom).1; simp [Category.assoc]
      · apply (cancel_mono (SSet.Subcomplex.topIso _).hom).1; simp [Category.assoc]
    apply po₀.hom_ext
    · rw [← Category.assoc, ← simplicialJoinInl_naturality a (𝟙 T), Category.assoc,
        po.inl_desc]
      exact eL.property
    · rw [← Category.assoc, ← simplicialJoinInl_naturality b (𝟙 T), Category.assoc,
        po.inr_desc]
      exact eR.property
  refine ⟨(simplicialUndercategoryHomEquiv p T).symm ⟨extMap, hextP⟩, ?_, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv (a ≫ p) T).injective
    apply Subtype.ext
    change (simplicialUndercategoryHomEquiv (a ≫ p) T
      ((simplicialUndercategoryHomEquiv p T).symm ⟨extMap, hextP⟩ ≫ fL)).val = eL.val
    rw [simplicialUndercategoryHomEquiv_change, Equiv.apply_symm_apply, Category.comp_id]
    exact po.inl_desc _ _ _
  · apply (simplicialUndercategoryHomEquiv (b ≫ p) T).injective
    apply Subtype.ext
    change (simplicialUndercategoryHomEquiv (b ≫ p) T
      ((simplicialUndercategoryHomEquiv p T).symm ⟨extMap, hextP⟩ ≫ fR)).val = eR.val
    rw [simplicialUndercategoryHomEquiv_change, Equiv.apply_symm_apply, Category.comp_id]
    exact po.inr_desc _ _ _
  · intro m hmL hmR
    apply (simplicialUndercategoryHomEquiv p T).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    apply po.hom_ext
    · rw [po.inl_desc]
      have hmL' : m ≫ fL = s.fst := by simpa only [PullbackCone.mk_fst] using hmL
      have h := congrArg (fun u ↦ (simplicialUndercategoryHomEquiv (a ≫ p) T u).val) hmL'
      simpa only [fL, simplicialUndercategoryHomEquiv_change, Category.comp_id] using h
    · rw [po.inr_desc]
      have hmR' : m ≫ fR = s.snd := by simpa only [PullbackCone.mk_snd] using hmR
      have h := congrArg (fun u ↦ (simplicialUndercategoryHomEquiv (b ≫ p) T u).val) hmR'
      simpa only [fR, simplicialUndercategoryHomEquiv_change, Category.comp_id] using h

/-! ### Reindexing and opposite duality for colimit and limit diagrams -/

/-- Reindexing an undercategory along an isomorphism `K' ≅ K` is an isomorphism. -/
private def simplicialUndercategoryIsoOfIso {K K' C : SSet.{u}} (e : K' ≅ K)
    {p : K ⟶ C} {r : K' ⟶ C} (hr : e.hom ≫ p = r) :
    simplicialUndercategory p ≅ simplicialUndercategory r where
  hom := simplicialUndercategoryChange (r := r) p e.hom (𝟙 C) (by rw [Category.comp_id, hr])
  inv := simplicialUndercategoryChange (r := p) r e.inv (𝟙 C) (by
    rw [Category.comp_id, ← hr, ← Category.assoc, e.inv_hom_id, Category.id_comp])
  hom_inv_id := by
    apply Yoneda.fullyFaithful.map_injective; ext T x
    change (x ≫ _) ≫ _ = x
    apply (simplicialUndercategoryHomEquiv p T.unop).injective; apply Subtype.ext
    simp only [simplicialUndercategoryHomEquiv_change, Category.comp_id,
      ← Category.assoc, joinMap_comp, Iso.inv_hom_id, joinMap_id, Category.id_comp]
  inv_hom_id := by
    apply Yoneda.fullyFaithful.map_injective; ext T x
    change (x ≫ _) ≫ _ = x
    apply (simplicialUndercategoryHomEquiv r T.unop).injective; apply Subtype.ext
    simp only [simplicialUndercategoryHomEquiv_change, Category.comp_id,
      ← Category.assoc, joinMap_comp, Iso.hom_inv_id, joinMap_id, Category.id_comp]

/-- Reindexing a right-cone diagram along an isomorphism `K' ≅ K` preserves `IsColimitDiagram`. -/
theorem isColimitDiagram_iff_of_iso {K K' C : SSet.{u}} (e : K' ≅ K)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram f ↔
      IsColimitDiagram (simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ f) := by
  let kIso : simplicialJoin K' (Δ[0] : SSet.{u}) ≅ simplicialJoin K (Δ[0] : SSet.{u}) :=
    simplicialJoinBifunctor.mapIso (e.prod (Iso.refl (Δ[0] : SSet.{u})))
  let g := kIso.hom ≫ f
  have hcomp : simplicialJoinInl K' (Δ[0] : SSet.{u}) ≫ g = e.hom ≫ simplicialJoinInl K Δ[0] ≫ f := by
    dsimp only [g, kIso, Functor.mapIso_hom]
    change simplicialJoinInl K' Δ[0] ≫ simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 Δ[0]) ≫ f = _
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  rw [isColimitDiagram_iff_trivialKanFibrations_restrict,
    isColimitDiagram_iff_trivialKanFibrations_restrict]
  let aIso := simplicialUndercategoryIsoOfIso kIso (r := g) rfl
  let bIso := simplicialUndercategoryIsoOfIso e (r := simplicialJoinInl K' Δ[0] ≫ g) hcomp.symm
  let sqIso : Arrow.mk (simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ f) f
      (simplicialJoinInl K Δ[0]) (𝟙 C) (by simp)) ≅
      Arrow.mk (simplicialUndercategoryChange (r := simplicialJoinInl K' Δ[0] ≫ g) g
      (simplicialJoinInl K' Δ[0]) (𝟙 C) (by simp)) :=
    Arrow.isoMk aIso bIso (by
      apply Yoneda.fullyFaithful.map_injective; ext T x
      change (x ≫ aIso.hom) ≫ _ = (x ≫ _) ≫ bIso.hom
      apply (simplicialUndercategoryHomEquiv (simplicialJoinInl K' Δ[0] ≫ g) T.unop).injective
      apply Subtype.ext
      simp only [aIso, bIso, kIso, simplicialUndercategoryIsoOfIso, Arrow.mk_hom,
        simplicialUndercategoryHomEquiv_change, Category.comp_id, Functor.mapIso_hom]
      have hL : simplicialJoinBifunctor.map (simplicialJoinInl K' Δ[0] ×ₘ 𝟙 T.unop) ≫
          simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 Δ[0]) ×ₘ 𝟙 T.unop) =
          simplicialJoinBifunctor.map ((simplicialJoinInl K' Δ[0] ≫
            simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 Δ[0])) ×ₘ 𝟙 T.unop) := by
        rw [joinMap_comp, Category.id_comp]
      have hR : simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 T.unop) ≫
          simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 T.unop) =
          simplicialJoinBifunctor.map ((e.hom ≫ simplicialJoinInl K Δ[0]) ×ₘ 𝟙 T.unop) := by
        rw [joinMap_comp, Category.id_comp]
      change simplicialJoinBifunctor.map (simplicialJoinInl K' Δ[0] ×ₘ 𝟙 T.unop) ≫
          simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 Δ[0]) ×ₘ 𝟙 T.unop) ≫ _ =
        simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 T.unop) ≫
          simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 T.unop) ≫ _
      rw [← Category.assoc, hL, ← Category.assoc, hR, simplicialJoinInl_naturality])
  exact trivialKanFibrations_arrow_iso sqIso

private theorem isInfinityLimit_eq_diagram {K C : SSet.{u}} {p q : K ⟶ C} (h : p = q)
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hp : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f = p)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f = q) :
    IsInfinityLimit p ((simplicialOvercategoryVertexEquiv p).symm ⟨f, hp⟩) ↔
      IsInfinityLimit q ((simplicialOvercategoryVertexEquiv q).symm ⟨f, hq⟩) := by
  subst h; rfl

/-- Canonical opposite-join isomorphism `(K ⋆ Δ[n])ᵒᵖ ≅ Δ[n] ⋆ Kᵒᵖ`. -/
def opUnderJoinSimplexIso (K : SSet.{u}) (d : SimplexCategory) :
    (simplicialJoin K (SSet.stdSimplex.obj d)).op ≅
      simplicialJoin (SSet.stdSimplex.obj d) K.op :=
  simplicialJoinOpIso K (SSet.stdSimplex.obj d) ≪≫
    simplicialJoinBifunctor.mapIso ((stdSimplex.opIso d).prod (Iso.refl K.op))

/-- Canonical opposite-join isomorphism `(K ⋆ Δ[0])ᵒᵖ ≅ Δ[0] ⋆ Kᵒᵖ`. -/
def opUnderJoin0Iso (K : SSet.{u}) :
    (simplicialJoin K (Δ[0] : SSet.{u})).op ≅ simplicialJoin (Δ[0] : SSet.{u}) K.op :=
  opUnderJoinSimplexIso K ⦋0⦌

private theorem opUnderJoinSimplexIso_fixed (K : SSet.{u}) (d : SimplexCategory) :
    opFunctor.map (simplicialJoinInl K (SSet.stdSimplex.obj d)) ≫
        (opUnderJoinSimplexIso K d).hom =
      simplicialJoinInr (SSet.stdSimplex.obj d) K.op := by
  have h1 : opFunctor.map (simplicialJoinInl K (SSet.stdSimplex.obj d)) ≫
      (simplicialJoinOpIso K (SSet.stdSimplex.obj d)).hom =
      simplicialJoinInr (SSet.stdSimplex.obj d).op K.op :=
    simplicialJoinOpIso_inl K (SSet.stdSimplex.obj d)
  have h2 : simplicialJoinInr (SSet.stdSimplex.obj d).op K.op ≫
      simplicialJoinBifunctor.map ((stdSimplex.opIso d).hom ×ₘ 𝟙 K.op) =
      simplicialJoinInr (SSet.stdSimplex.obj d) K.op := by
    rw [simplicialJoinInr_naturality, Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans h2)

private theorem opUnderJoin0Iso_fixed (K : SSet.{u}) :
    opFunctor.map (simplicialJoinInl K (Δ[0] : SSet.{u})) ≫ (opUnderJoin0Iso K).hom =
      simplicialJoinInr (Δ[0] : SSet.{u}) K.op :=
  opUnderJoinSimplexIso_fixed K ⦋0⦌

private theorem opUnderJoin0Iso_inv_inr (K : SSet.{u}) :
    simplicialJoinInr (Δ[0] : SSet.{u}) K.op ≫ (opUnderJoin0Iso K).inv =
      opFunctor.map (simplicialJoinInl K (Δ[0] : SSet.{u})) := by
  rw [Iso.comp_inv_eq]
  exact (opUnderJoin0Iso_fixed K).symm

private theorem opUnderJoin0Iso_inv_inl (K : SSet.{u}) :
    simplicialJoinInl (Δ[0] : SSet.{u}) K.op ≫ (opUnderJoin0Iso K).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialJoinInr K (Δ[0] : SSet.{u})) := by
  rw [Iso.comp_inv_eq]
  have h1 : opFunctor.map (simplicialJoinInr K (Δ[0] : SSet.{u})) ≫
      (simplicialJoinOpIso K (Δ[0] : SSet.{u})).hom =
      simplicialJoinInl (Δ[0] : SSet.{u}).op K.op :=
    simplicialJoinOpIso_inr K (Δ[0] : SSet.{u})
  have h2 : simplicialJoinInl (Δ[0] : SSet.{u}).op K.op ≫
      simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).hom ×ₘ 𝟙 K.op) =
      (stdSimplex.opIso ⦋0⦌).hom ≫ simplicialJoinInl (Δ[0] : SSet.{u}) K.op :=
    simplicialJoinInl_naturality (stdSimplex.opIso ⦋0⦌).hom (𝟙 K.op)
  have h3 : opFunctor.map (simplicialJoinInr K (Δ[0] : SSet.{u})) ≫ (opUnderJoin0Iso K).hom =
      (stdSimplex.opIso ⦋0⦌).hom ≫ simplicialJoinInl (Δ[0] : SSet.{u}) K.op :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans h2)
  rw [Category.assoc, h3, Iso.inv_hom_id_assoc]

/-- Postcomposing a limit diagram with an isomorphism `C ≅ D` preserves `IsLimitDiagram`. -/
private theorem isLimitDiagram_iff_postcomp_iso {K C D : SSet.{u}}
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) (e : C ≅ D) :
    IsLimitDiagram f ↔ IsLimitDiagram (f ≫ e.hom) := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f
  let eOver : simplicialOvercategory p ≅ simplicialOvercategory (p ≫ e.hom) :=
    { hom := simplicialOvercategoryChange (r := p ≫ e.hom) p (𝟙 K) e.hom (by simp)
      inv := simplicialOvercategoryChange (r := p) (p ≫ e.hom) (𝟙 K) e.inv (by simp)
      hom_inv_id := by
        apply Yoneda.fullyFaithful.map_injective; ext T x
        change (x ≫ _) ≫ _ = x
        apply (simplicialOvercategoryHomEquiv p T.unop).injective; apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_change,
          joinMap_id, Category.id_comp, Category.id_comp, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
      inv_hom_id := by
        apply Yoneda.fullyFaithful.map_injective; ext T x
        change (x ≫ _) ≫ _ = x
        apply (simplicialOvercategoryHomEquiv (p ≫ e.hom) T.unop).injective; apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_change,
          joinMap_id, Category.id_comp, Category.id_comp, Category.assoc, Iso.inv_hom_id,
          Category.comp_id] }
  have hc : eOver.hom.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) =
      (simplicialOvercategoryVertexEquiv (p ≫ e.hom)).symm ⟨f ≫ e.hom, by simp [p]⟩ := by
    apply (simplicialOvercategoryVertexEquiv (p ≫ e.hom)).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, simplicialOvercategoryVertexEquiv_apply]
    have hcomp : SSet.yonedaEquiv.symm
        (eOver.hom.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩)) =
        SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) ≫ eOver.hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hcomp, simplicialOvercategoryHomEquiv_change, joinMap_id, Category.id_comp]
    have hf : SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) =
        (simplicialOvercategoryHomEquiv p Δ[0]).symm ⟨f, rfl⟩ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact simplicialOvercategoryVertexEquiv_symm_apply p ⟨f, rfl⟩
    rw [hf, Equiv.apply_symm_apply]
  have heq : p ≫ e.hom = simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f ≫ e.hom := by
    simp [p, Category.assoc]
  rw [IsLimitDiagram, IsLimitDiagram, IsInfinityLimit, IsInfinityLimit]
  have hiso : IsFinal (simplicialOvercategory p) ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) ↔
      IsFinal (simplicialOvercategory (p ≫ e.hom))
        (eOver.hom.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩)) := by
    refine ⟨fun h ↦ IsFinal.map_iso h eOver, fun h ↦ ?_⟩
    have h' := IsFinal.map_iso h eOver.symm
    rwa [Iso.symm_hom, Iso.hom_inv_id_app_apply] at h'
  rw [hiso, hc]
  exact isInfinityLimit_eq_diagram heq (f ≫ e.hom) (by simp [p]) rfl

private def simplicialUndercategoryOpObjEquiv {K C : SSet.{u}} (p : K ⟶ C)
    (d : SimplexCategory) :
    (simplicialUndercategory p).op.obj (op d) ≃
      (simplicialOvercategory (opFunctor.map p)).obj (op d) :=
  let opIso := opUnderJoinSimplexIso K d
  let opFF := SSet.opEquivalence.fullyFaithfulFunctor
  let mid :
      { g : simplicialJoin K (SSet.stdSimplex.obj d) ⟶ C //
          simplicialJoinInl K (SSet.stdSimplex.obj d) ≫ g = p } ≃
      { h : simplicialJoin (SSet.stdSimplex.obj d) K.op ⟶ C.op //
          simplicialJoinInr (SSet.stdSimplex.obj d) K.op ≫ h = opFunctor.map p } :=
    { toFun := fun ⟨g, hg⟩ ↦
        ⟨opIso.inv ≫ opFunctor.map g, by
          rw [← Category.assoc]
          have h1 : simplicialJoinInr (SSet.stdSimplex.obj d) K.op ≫ opIso.inv =
              opFunctor.map (simplicialJoinInl K (SSet.stdSimplex.obj d)) := by
            rw [Iso.comp_inv_eq]; exact (opUnderJoinSimplexIso_fixed K d).symm
          rw [h1, ← Functor.map_comp, hg]⟩
      invFun := fun ⟨h, hh⟩ ↦
        ⟨opFF.preimage (opIso.hom ≫ h), by
          apply opFF.map_injective
          rw [Functor.map_comp, opFF.map_preimage]
          change opFunctor.map (simplicialJoinInl K (SSet.stdSimplex.obj d)) ≫
              opIso.hom ≫ h = opFunctor.map p
          rw [← Category.assoc, opUnderJoinSimplexIso_fixed K d, hh]⟩
      left_inv := fun ⟨g, hg⟩ ↦ by
        apply Subtype.ext
        apply opFF.map_injective
        rw [opFF.map_preimage]
        change opIso.hom ≫ opIso.inv ≫ opFunctor.map g = opFunctor.map g
        rw [Iso.hom_inv_id_assoc]
      right_inv := fun ⟨h, hh⟩ ↦ by
        apply Subtype.ext
        change opIso.inv ≫ opEquivalence.functor.map (opFF.preimage (opIso.hom ≫ h)) = h
        rw [opFF.map_preimage]
        change opIso.inv ≫ opIso.hom ≫ h = h
        rw [Iso.inv_hom_id_assoc] }
  SSet.opObjEquiv.trans <|
    SSet.yonedaEquiv.symm.trans <|
      (simplicialUndercategoryHomEquiv p (SSet.stdSimplex.obj d)).trans <|
        mid.trans <|
          (simplicialOvercategoryHomEquiv (opFunctor.map p) (SSet.stdSimplex.obj d)).symm.trans
            SSet.yonedaEquiv

private theorem simplicialUndercategoryOpObjEquiv_apply {K C : SSet.{u}} (p : K ⟶ C)
    (d : SimplexCategory) (x : (simplicialUndercategory p).op.obj (op d)) :
    (simplicialOvercategoryHomEquiv (opFunctor.map p) (SSet.stdSimplex.obj d)
        (SSet.yonedaEquiv.symm (simplicialUndercategoryOpObjEquiv p d x))).val =
      (opUnderJoinSimplexIso K d).inv ≫ opFunctor.map
        (simplicialUndercategoryHomEquiv p (SSet.stdSimplex.obj d)
          (SSet.yonedaEquiv.symm (SSet.opObjEquiv x))).val := by
  dsimp only [simplicialUndercategoryOpObjEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- The opposite of a Book undercategory `C_{p/}` is canonically isomorphic to the Book
overcategory `(Cᵒᵖ)_{/pᵒᵖ}`. -/
def simplicialUndercategoryOpIso {K C : SSet.{u}} (p : K ⟶ C) :
    (simplicialUndercategory p).op ≅ simplicialOvercategory (opFunctor.map p) := by
  refine NatIso.ofComponents (fun d ↦ Equiv.toIso (simplicialUndercategoryOpObjEquiv p d.unop)) ?_
  intro d₁ d₂ α
  ext x
  apply SSet.yonedaEquiv.symm.injective
  apply (simplicialOvercategoryHomEquiv (opFunctor.map p) (SSet.stdSimplex.obj d₂.unop)).injective
  apply Subtype.ext
  change (simplicialOvercategoryHomEquiv (opFunctor.map p) (SSet.stdSimplex.obj d₂.unop)
      (SSet.yonedaEquiv.symm (simplicialUndercategoryOpObjEquiv p d₂.unop
        ((simplicialUndercategory p).op.map α x)))).val =
    (simplicialOvercategoryHomEquiv (opFunctor.map p) (SSet.stdSimplex.obj d₂.unop)
      (SSet.yonedaEquiv.symm ((simplicialOvercategory (opFunctor.map p)).map α
        (simplicialUndercategoryOpObjEquiv p d₁.unop x)))).val
  have hR : SSet.yonedaEquiv.symm ((simplicialOvercategory (opFunctor.map p)).map α
        (simplicialUndercategoryOpObjEquiv p d₁.unop x)) =
      SSet.stdSimplex.map α.unop ≫
        SSet.yonedaEquiv.symm (simplicialUndercategoryOpObjEquiv p d₁.unop x) := by
    apply SSet.yonedaEquiv.injective
    have h := SSet.yonedaEquiv_naturality α.unop
      (SSet.yonedaEquiv.symm (simplicialUndercategoryOpObjEquiv p d₁.unop x))
    rw [Quiver.Hom.op_unop] at h
    simpa only [Equiv.apply_symm_apply] using h
  rw [simplicialUndercategoryOpObjEquiv_apply, hR, simplicialOvercategoryHomEquiv_naturality,
    simplicialUndercategoryOpObjEquiv_apply]
  have hop : SSet.yonedaEquiv.symm (SSet.opObjEquiv ((simplicialUndercategory p).op.map α x)) =
      SSet.stdSimplex.map (SimplexCategory.rev.map α.unop) ≫
        SSet.yonedaEquiv.symm (SSet.opObjEquiv x) := by
    apply SSet.yonedaEquiv.injective
    have h := SSet.yonedaEquiv_naturality (SimplexCategory.rev.map α.unop)
      (SSet.yonedaEquiv.symm (SSet.opObjEquiv x))
    rw [Equiv.apply_symm_apply] at h ⊢
    exact h
  rw [hop, simplicialUndercategoryHomEquiv_naturality, Functor.map_comp,
    ← Category.assoc, ← Category.assoc]
  congr 1
  let e₁ : (simplicialJoin K (SSet.stdSimplex.obj d₁.unop)).op ≅
      simplicialJoin (SSet.stdSimplex.obj d₁.unop).op K.op :=
    simplicialJoinOpIso K (SSet.stdSimplex.obj d₁.unop)
  let e₂ : (simplicialJoin K (SSet.stdSimplex.obj d₂.unop)).op ≅
      simplicialJoin (SSet.stdSimplex.obj d₂.unop).op K.op :=
    simplicialJoinOpIso K (SSet.stdSimplex.obj d₂.unop)
  have hn : opFunctor.map (simplicialJoinBifunctor.map
        (𝟙 K ×ₘ SSet.stdSimplex.map (SimplexCategory.rev.map α.unop))) ≫ e₁.hom =
      e₂.hom ≫ simplicialJoinBifunctor.map
        (opFunctor.map (SSet.stdSimplex.map (SimplexCategory.rev.map α.unop)) ×ₘ 𝟙 K.op) := by
    have h := LeanFormalizations.Quasicategories.simplicialJoinOpIso_naturality
      (𝟙 K) (SSet.stdSimplex.map (SimplexCategory.rev.map α.unop))
    have hid : opFunctor.map (𝟙 K) = 𝟙 K.op := opFunctor.map_id _
    rw [hid] at h
    exact h
  have hinv : e₂.inv ≫ opFunctor.map (simplicialJoinBifunctor.map
        (𝟙 K ×ₘ SSet.stdSimplex.map (SimplexCategory.rev.map α.unop))) =
      simplicialJoinBifunctor.map
        (opFunctor.map (SSet.stdSimplex.map (SimplexCategory.rev.map α.unop)) ×ₘ 𝟙 K.op) ≫
      e₁.inv := by
    apply (cancel_mono e₁.hom).1
    rw [Category.assoc, hn, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (simplicialJoinBifunctor.map ((stdSimplex.opIso d₂.unop).inv ×ₘ 𝟙 K.op) ≫ e₂.inv) ≫
      opFunctor.map (simplicialJoinBifunctor.map
        (𝟙 K ×ₘ SSet.stdSimplex.map (SimplexCategory.rev.map α.unop))) =
    simplicialJoinBifunctor.map (SSet.stdSimplex.map α.unop ×ₘ 𝟙 K.op) ≫
      simplicialJoinBifunctor.map ((stdSimplex.opIso d₁.unop).inv ×ₘ 𝟙 K.op) ≫ e₁.inv
  rw [Category.assoc, hinv, ← Category.assoc, joinMap_comp, Category.id_comp,
    ← Category.assoc, joinMap_comp, Category.id_comp, stdSimplex_opIso_inv_naturality]

/-- A right-cone diagram `f : K ⋆ Δ[0] ⟶ C` is a colimit diagram (`IsColimitDiagram f`) if and
only if its opposite left-cone diagram `Δ[0] ⋆ Kᵒᵖ ⟶ Cᵒᵖ` is a limit diagram (`IsLimitDiagram`). -/
theorem isColimitDiagram_iff_isLimitDiagram_op {K C : SSet.{u}}
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram f ↔
      IsLimitDiagram ((opUnderJoin0Iso K).inv ≫ opFunctor.map f) := by
  let p := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨f, rfl⟩
  let fop : simplicialJoin (Δ[0] : SSet.{u}) K.op ⟶ C.op :=
    (opUnderJoin0Iso K).inv ≫ opFunctor.map f
  have hfop_inr : simplicialJoinInr (Δ[0] : SSet.{u}) K.op ≫ fop = opFunctor.map p := by
    dsimp only [fop, p]
    rw [← Category.assoc, opUnderJoin0Iso_inv_inr, ← Functor.map_comp]
  have hc_map : (simplicialUndercategoryOpIso p).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm c) =
      (simplicialOvercategoryVertexEquiv (opFunctor.map p)).symm ⟨fop, hfop_inr⟩ := by
    apply (simplicialOvercategoryVertexEquiv (opFunctor.map p)).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, simplicialOvercategoryVertexEquiv_apply]
    change (simplicialOvercategoryHomEquiv (opFunctor.map p) Δ[0]
      (SSet.yonedaEquiv.symm (simplicialUndercategoryOpObjEquiv p ⦋0⦌ (SSet.opObjEquiv.symm c)))).val = fop
    rw [simplicialUndercategoryOpObjEquiv_apply, Equiv.apply_symm_apply]
    have hc_eq : SSet.yonedaEquiv.symm c = (simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨f, rfl⟩ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact simplicialUndercategoryVertexEquiv_symm_apply p ⟨f, rfl⟩
    rw [hc_eq, Equiv.apply_symm_apply]
    rfl
  rw [IsColimitDiagram, IsInfinityColimit, isInitial_iff_isFinal_op]
  have hiso : IsFinal (simplicialUndercategory p).op (SSet.opObjEquiv.symm c) ↔
      IsFinal (simplicialOvercategory (opFunctor.map p))
        ((simplicialUndercategoryOpIso p).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm c)) := by
    refine ⟨fun h ↦ IsFinal.map_iso h (simplicialUndercategoryOpIso p), fun h ↦ ?_⟩
    have h' := IsFinal.map_iso h (simplicialUndercategoryOpIso p).symm
    rwa [Iso.symm_hom, Iso.hom_inv_id_app_apply] at h'
  rw [hiso, hc_map]
  exact isInfinityLimit_eq_diagram hfop_inr.symm fop hfop_inr rfl

/-! ### Nerve-product identification and squares (HTT §4.4.2) -/

/-- The nerve of a product of categories is canonically isomorphic to the tensor product of their
nerves. -/
def nerveProdIso (A B : Type u) [Category.{u} A] [Category.{u} B] :
    nerve (A × B) ≅ nerve A ⊗ nerve B :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun F ↦ (F ⋙ CategoryTheory.Prod.fst A B, F ⋙ CategoryTheory.Prod.snd A B)
      invFun := fun ⟨F₁, F₂⟩ ↦ Functor.prod' F₁ F₂
      left_inv := fun F ↦ CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp; rfl)
      right_inv := fun ⟨F₁, F₂⟩ ↦ Prod.ext
        (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp; rfl))
        (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp; rfl)) })
    (fun _ ↦ by ext F; exact Prod.ext rfl rfl)

/-- Helper: an order isomorphism of `Type u` partial orders induces an isomorphism of their
nerves. -/
private def nerveIsoOfOrderIso {P Q : Type u} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    nerve P ≅ nerve Q where
  hom := nerveMap e.monotone.functor
  inv := nerveMap e.symm.monotone.functor
  hom_inv_id := by
    rw [nerveMap_comp']
    have h : e.monotone.functor ⋙ e.symm.monotone.functor = 𝟭 P :=
      CategoryTheory.Functor.ext (fun x ↦ e.symm_apply_apply x)
        (fun _ _ _ ↦ Subsingleton.elim _ _)
    rw [h, nerveMap_id']
  inv_hom_id := by
    rw [nerveMap_comp']
    have h : e.symm.monotone.functor ⋙ e.monotone.functor = 𝟭 Q :=
      CategoryTheory.Functor.ext (fun x ↦ e.apply_symm_apply x)
        (fun _ _ _ ↦ Subsingleton.elim _ _)
    rw [h, nerveMap_id']

/-- The poset `Fin 2 × Fin 2` lifted to `Type u`, whose nerve is `Δ[1] ⊗ Δ[1]`. -/
abbrev SquarePoset : Type u := ULift.{u} (Fin 2 × Fin 2)

/-- The 3-element span subposet `{ (0,0), (1,0), (0,1) }` of `Fin 2 × Fin 2`. -/
abbrev SpanPoset : Type u := ULift.{u} { p : Fin 2 × Fin 2 // p ≠ (1, 1) }

/-- The 3-element cospan subposet `{ (1,0), (0,1), (1,1) }` of `Fin 2 × Fin 2`. -/
abbrev CospanPoset : Type u := ULift.{u} { p : Fin 2 × Fin 2 // p ≠ (0, 0) }

/-- Identification `Δ[1] ⊗ Δ[1] ≅ N(Fin 2 × Fin 2)`. -/
@[expose]
def squareIsoNerve : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≅ nerve SquarePoset.{u} :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun ⟨x, y⟩ ↦
        { obj := fun k ↦ ⟨(stdSimplex.asOrderHom x k, stdSimplex.asOrderHom y k)⟩
          map := fun {i j} hij ↦ homOfLE
            (show (⟨(stdSimplex.asOrderHom x i, stdSimplex.asOrderHom y i)⟩ : SquarePoset.{u}) ≤
              ⟨(stdSimplex.asOrderHom x j, stdSimplex.asOrderHom y j)⟩ from
              ⟨(stdSimplex.asOrderHom x).monotone (leOfHom hij),
                (stdSimplex.asOrderHom y).monotone (leOfHom hij)⟩) }
      invFun := fun F ↦
        (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun k ↦ (F.obj k).down.1, fun i j hij ↦
            have h : F.obj i ≤ F.obj j := leOfHom (F.map (homOfLE hij))
            h.1⟩),
         stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun k ↦ (F.obj k).down.2, fun i j hij ↦
            have h : F.obj i ≤ F.obj j := leOfHom (F.map (homOfLE hij))
            h.2⟩))
      left_inv := fun ⟨x, y⟩ ↦ Prod.ext (stdSimplex.ext _ _ fun _ ↦ rfl)
        (stdSimplex.ext _ _ fun _ ↦ rfl)
      right_inv := fun F ↦ CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) })
    (fun _ ↦ by ext ⟨x, y⟩ k <;> rfl)

private def spanObjToFin3 (p : Fin 2 × Fin 2) : Fin 3 :=
  if p = (0, 0) then 0 else if p = (1, 0) then 1 else 2

private def spanToFin3 (p : SpanPoset.{u}) : Fin 3 :=
  spanObjToFin3 p.down.1

private theorem spanObjToFin3_mono :
    ∀ p q : Fin 2 × Fin 2, p ≠ (1, 1) → q ≠ (1, 1) → p ≤ q →
      spanObjToFin3 p ≤ spanObjToFin3 q := by
  decide

private theorem spanObjToFin3_incomp :
    ∀ p q : Fin 2 × Fin 2, p ≠ (1, 1) → q ≠ (1, 1) →
      spanObjToFin3 p = 1 → spanObjToFin3 q = 2 → ¬ (p ≤ q) ∧ ¬ (q ≤ p) := by
  decide

private def fin3ToSpan (k : Fin 3) : SpanPoset.{u} :=
  match k with
  | ⟨0, _⟩ => ⟨⟨(0, 0), by decide⟩⟩
  | ⟨1, _⟩ => ⟨⟨(1, 0), by decide⟩⟩
  | ⟨2, _⟩ => ⟨⟨(0, 1), by decide⟩⟩

/-- Canonical isomorphism `Λ²₀ ≅ N(SpanPoset)` sending `0 ↦ (0, 0)`, `1 ↦ (1, 0)`, `2 ↦ (0, 1)`. -/
def horn20IsoNerveSpan : (horn 2 (0 : Fin 3) : SSet.{u}) ≅ nerve SpanPoset.{u} := by
  refine NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun ⟨x, hx⟩ ↦
        { obj := fun k ↦ fin3ToSpan (stdSimplex.asOrderHom x k)
          map := fun {i j} hij ↦ homOfLE (by
            have hle : stdSimplex.asOrderHom x i ≤ stdSimplex.asOrderHom x j :=
              (stdSimplex.asOrderHom x).monotone (leOfHom hij)
            have hne12 : ¬ (stdSimplex.asOrderHom x i = 1 ∧ stdSimplex.asOrderHom x j = 2) := by
              rintro ⟨h1, h2⟩
              have hx' : Set.range (stdSimplex.asOrderHom x) ∪ {0} ≠ Set.univ := by
                simpa [horn_obj] using hx
              apply hx'
              ext a
              simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ, iff_true]
              fin_cases a
              · exact Or.inr rfl
              · exact Or.inl ⟨i, h1⟩
              · exact Or.inl ⟨j, h2⟩
            generalize stdSimplex.asOrderHom x i = hi at hle hne12 ⊢
            generalize stdSimplex.asOrderHom x j = hj at hle hne12 ⊢
            fin_cases hi <;> fin_cases hj <;> simp_all [fin3ToSpan, ULift.up_le])
          map_id := fun _ ↦ rfl
          map_comp := fun _ _ ↦ rfl }
      invFun := fun F ↦
        let m : Fin (d.unop.len + 1) →o Fin 3 :=
          ⟨fun k ↦ spanToFin3 (F.obj k), fun i j hij ↦
            spanObjToFin3_mono (F.obj i).down.1 (F.obj j).down.1 (F.obj i).down.2 (F.obj j).down.2
              (ULift.up_le.1 (leOfHom (F.map (homOfLE hij))))⟩
        ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk m), by
          rw [horn_obj]
          intro huniv
          have h1 : (1 : Fin 3) ∈ Set.range m := by
            have h : (1 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom (stdSimplex.objEquiv.symm
              (SimplexCategory.Hom.mk m))) ∪ {0} := by
              rw [huniv]; trivial
            rcases h with ⟨i, hi⟩ | h0
            · exact ⟨i, hi⟩
            · exact absurd h0 (by decide)
          have h2 : (2 : Fin 3) ∈ Set.range m := by
            have h : (2 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom (stdSimplex.objEquiv.symm
              (SimplexCategory.Hom.mk m))) ∪ {0} := by
              rw [huniv]; trivial
            rcases h with ⟨j, hj⟩ | h0
            · exact ⟨j, hj⟩
            · exact absurd h0 (by decide)
          obtain ⟨i, hi⟩ := h1
          obtain ⟨j, hj⟩ := h2
          have hinc := spanObjToFin3_incomp (F.obj i).down.1 (F.obj j).down.1
            (F.obj i).down.2 (F.obj j).down.2 hi hj
          rcases le_total i j with hij | hji
          · exact hinc.1 (ULift.up_le.1 (leOfHom (F.map (homOfLE hij))))
          · exact hinc.2 (ULift.up_le.1 (leOfHom (F.map (homOfLE hji))))⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        apply stdSimplex.ext
        intro k
        change spanToFin3 (fin3ToSpan (stdSimplex.asOrderHom x k)) = stdSimplex.asOrderHom x k
        generalize stdSimplex.asOrderHom x k = hk
        fin_cases hk <;> rfl
      right_inv := fun F ↦ by
        refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        change fin3ToSpan (spanToFin3 (F.obj k)) = F.obj k
        obtain ⟨⟨⟨a, b⟩, hne⟩⟩ := F.obj k
        fin_cases a <;> fin_cases b <;> simp_all [spanToFin3, spanObjToFin3, fin3ToSpan]
        exact absurd rfl hne }) ?_
  intro d₁ d₂ α
  ext ⟨x, hx⟩ <;> rfl

private def cospanObjToFin3 (p : Fin 2 × Fin 2) : Fin 3 :=
  if p = (1, 0) then 0 else if p = (0, 1) then 1 else 2

private def cospanToFin3 (p : CospanPoset.{u}) : Fin 3 :=
  cospanObjToFin3 p.down.1

private theorem cospanObjToFin3_mono :
    ∀ p q : Fin 2 × Fin 2, p ≠ (0, 0) → q ≠ (0, 0) → p ≤ q →
      cospanObjToFin3 p ≤ cospanObjToFin3 q := by
  decide

private theorem cospanObjToFin3_incomp :
    ∀ p q : Fin 2 × Fin 2, p ≠ (0, 0) → q ≠ (0, 0) →
      cospanObjToFin3 p = 0 → cospanObjToFin3 q = 1 → ¬ (p ≤ q) ∧ ¬ (q ≤ p) := by
  decide

private def fin3ToCospan (k : Fin 3) : CospanPoset.{u} :=
  match k with
  | ⟨0, _⟩ => ⟨⟨(1, 0), by decide⟩⟩
  | ⟨1, _⟩ => ⟨⟨(0, 1), by decide⟩⟩
  | ⟨2, _⟩ => ⟨⟨(1, 1), by decide⟩⟩

/-- Canonical isomorphism `Λ²₂ ≅ N(CospanPoset)` sending `0 ↦ (1, 0)`, `1 ↦ (0, 1)`, `2 ↦ (1, 1)`. -/
def horn22IsoNerveCospan : (horn 2 (2 : Fin 3) : SSet.{u}) ≅ nerve CospanPoset.{u} := by
  refine NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun ⟨x, hx⟩ ↦
        { obj := fun k ↦ fin3ToCospan (stdSimplex.asOrderHom x k)
          map := fun {i j} hij ↦ homOfLE (by
            have hle : stdSimplex.asOrderHom x i ≤ stdSimplex.asOrderHom x j :=
              (stdSimplex.asOrderHom x).monotone (leOfHom hij)
            have hne01 : ¬ (stdSimplex.asOrderHom x i = 0 ∧ stdSimplex.asOrderHom x j = 1) := by
              rintro ⟨h0, h1⟩
              have hx' : Set.range (stdSimplex.asOrderHom x) ∪ {2} ≠ Set.univ := by
                simpa [horn_obj] using hx
              apply hx'
              ext a
              simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ, iff_true]
              fin_cases a
              · exact Or.inl ⟨i, h0⟩
              · exact Or.inl ⟨j, h1⟩
              · exact Or.inr rfl
            generalize stdSimplex.asOrderHom x i = hi at hle hne01 ⊢
            generalize stdSimplex.asOrderHom x j = hj at hle hne01 ⊢
            fin_cases hi <;> fin_cases hj <;> simp_all [fin3ToCospan, ULift.up_le])
          map_id := fun _ ↦ rfl
          map_comp := fun _ _ ↦ rfl }
      invFun := fun F ↦
        let m : Fin (d.unop.len + 1) →o Fin 3 :=
          ⟨fun k ↦ cospanToFin3 (F.obj k), fun i j hij ↦
            cospanObjToFin3_mono (F.obj i).down.1 (F.obj j).down.1 (F.obj i).down.2 (F.obj j).down.2
              (ULift.up_le.1 (leOfHom (F.map (homOfLE hij))))⟩
        ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk m), by
          rw [horn_obj]
          intro huniv
          have h0 : (0 : Fin 3) ∈ Set.range m := by
            have h : (0 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom (stdSimplex.objEquiv.symm
              (SimplexCategory.Hom.mk m))) ∪ {2} := by
              rw [huniv]; trivial
            rcases h with ⟨i, hi⟩ | h2
            · exact ⟨i, hi⟩
            · exact absurd h2 (by decide)
          have h1 : (1 : Fin 3) ∈ Set.range m := by
            have h : (1 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom (stdSimplex.objEquiv.symm
              (SimplexCategory.Hom.mk m))) ∪ {2} := by
              rw [huniv]; trivial
            rcases h with ⟨j, hj⟩ | h2
            · exact ⟨j, hj⟩
            · exact absurd h2 (by decide)
          obtain ⟨i, hi⟩ := h0
          obtain ⟨j, hj⟩ := h1
          have hinc := cospanObjToFin3_incomp (F.obj i).down.1 (F.obj j).down.1
            (F.obj i).down.2 (F.obj j).down.2 hi hj
          rcases le_total i j with hij | hji
          · exact hinc.1 (ULift.up_le.1 (leOfHom (F.map (homOfLE hij))))
          · exact hinc.2 (ULift.up_le.1 (leOfHom (F.map (homOfLE hji))))⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        apply stdSimplex.ext
        intro k
        change cospanToFin3 (fin3ToCospan (stdSimplex.asOrderHom x k)) = stdSimplex.asOrderHom x k
        generalize stdSimplex.asOrderHom x k = hk
        fin_cases hk <;> rfl
      right_inv := fun F ↦ by
        refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        change fin3ToCospan (cospanToFin3 (F.obj k)) = F.obj k
        obtain ⟨⟨⟨a, b⟩, hne⟩⟩ := F.obj k
        fin_cases a <;> fin_cases b <;> simp_all [cospanToFin3, cospanObjToFin3, fin3ToCospan]
        exact absurd rfl hne }) ?_
  intro d₁ d₂ α
  ext ⟨x, hx⟩ <;> rfl

/-- Helper: `Δ[0] ≅ N(Discrete PUnit)`. -/
private def stdZeroIsoNerveDiscretePUnit :
    (Δ[0] : SSet.{u}) ≅ nerve (Discrete PUnit.{u + 1}) :=
  stdSimplex.isoNerve 0 ≪≫
    { hom := nerveMap
        { obj := fun _ ↦ ⟨PUnit.unit⟩
          map := fun _ ↦ 𝟙 _ }
      inv := nerveMap
        { obj := fun _ ↦ ⟨0⟩
          map := fun _ ↦ 𝟙 _ }
      hom_inv_id := by
        ext d x
        exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
      inv_hom_id := by
        ext d x }

private theorem joinRightUnit_hom_subsingleton {P : Type u} [PartialOrder P]
    {x y : Join P (Discrete PUnit.{u + 1})} (f g : x ⟶ y) : f = g := by
  cases x <;> cases y
  · apply ULift.ext; exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _
  · exact (f : PEmpty).elim
  · apply ULift.ext; exact Subsingleton.elim _ _

private theorem joinLeftUnit_hom_subsingleton {P : Type u} [PartialOrder P]
    {x y : Join (Discrete PUnit.{u + 1}) P} (f g : x ⟶ y) : f = g := by
  cases x <;> cases y
  · apply ULift.ext; exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _
  · exact (f : PEmpty).elim
  · apply ULift.ext; exact Subsingleton.elim _ _

private def joinRemoveTopNerveIso {Q : Type} [PartialOrder Q] [DecidableEq Q]
    (top : Q) (htop : ∀ q : Q, q ≤ top) :
    nerve (Join (ULift.{u} { q : Q // q ≠ top }) (Discrete PUnit.{u + 1})) ≅ nerve (ULift.{u} Q) := by
  let toQ : Join (ULift.{u} { q : Q // q ≠ top }) (Discrete PUnit.{u + 1}) ⥤ ULift.{u} Q :=
    { obj := fun x ↦ match x with
        | .left p => ⟨p.down.1⟩
        | .right _ => ⟨top⟩
      map := fun {x y} f ↦ homOfLE (by
        cases x with
        | left p =>
          cases y with
          | left q => exact ULift.up_le.2 (ULift.up_le.1 (leOfHom f.down))
          | right _ => exact ULift.up_le.2 (htop p.down.1)
        | right _ =>
          cases y with
          | left _ => exact (f : PEmpty).elim
          | right _ => exact le_rfl)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  let fromQObj : ULift.{u} Q → Join (ULift.{u} { q : Q // q ≠ top }) (Discrete PUnit.{u + 1}) :=
    fun p ↦ if h : p.down = top then .right ⟨PUnit.unit⟩ else .left ⟨⟨p.down, h⟩⟩
  let fromQ : ULift.{u} Q ⥤ Join (ULift.{u} { q : Q // q ≠ top }) (Discrete PUnit.{u + 1}) :=
    { obj := fromQObj
      map := fun {x y} f ↦ by
        have hle : x.down ≤ y.down := ULift.up_le.1 (leOfHom f)
        dsimp only [fromQObj]
        split_ifs with hx hy hy
        · exact ULift.up (𝟙 _)
        · exact (hy (le_antisymm (htop y.down) (hx ▸ hle))).elim
        · exact PUnit.unit
        · exact ULift.up (homOfLE (ULift.up_le.2 hle))
      map_id := fun _ ↦ joinRightUnit_hom_subsingleton _ _
      map_comp := fun _ _ ↦ joinRightUnit_hom_subsingleton _ _ }
  refine { hom := nerveMap toQ, inv := nerveMap fromQ, hom_inv_id := ?_, inv_hom_id := ?_ }
  · rw [nerveMap_comp']
    have h : toQ ⋙ fromQ = 𝟭 _ :=
      CategoryTheory.Functor.ext (fun x ↦ by
        cases x with
        | left p => dsimp [toQ, fromQ, fromQObj]; rw [dite_eq_right p.down.2]
        | right u => cases u; dsimp [toQ, fromQ, fromQObj]; rw [dite_eq_left rfl])
        (fun _ _ _ ↦ joinRightUnit_hom_subsingleton _ _)
    rw [h, nerveMap_id']
  · rw [nerveMap_comp']
    have h : fromQ ⋙ toQ = 𝟭 _ :=
      CategoryTheory.Functor.ext (fun x ↦ by
        dsimp [toQ, fromQ, fromQObj]
        split_ifs with hx
        · exact ULift.ext hx.symm
        · rfl)
        (fun _ _ _ ↦ Subsingleton.elim _ _)
    rw [h, nerveMap_id']

private def joinRemoveBotNerveIso {Q : Type} [PartialOrder Q] [DecidableEq Q]
    (bot : Q) (hbot : ∀ q : Q, bot ≤ q) :
    nerve (Join (Discrete PUnit.{u + 1}) (ULift.{u} { q : Q // q ≠ bot })) ≅ nerve (ULift.{u} Q) := by
  let toQ : Join (Discrete PUnit.{u + 1}) (ULift.{u} { q : Q // q ≠ bot }) ⥤ ULift.{u} Q :=
    { obj := fun x ↦ match x with
        | .left _ => ⟨bot⟩
        | .right p => ⟨p.down.1⟩
      map := fun {x y} f ↦ homOfLE (by
        cases x with
        | left _ =>
          cases y with
          | left _ => exact le_rfl
          | right q => exact ULift.up_le.2 (hbot q.down.1)
        | right p =>
          cases y with
          | left _ => exact (f : PEmpty).elim
          | right q => exact ULift.up_le.2 (ULift.up_le.1 (leOfHom f.down)))
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  let fromQObj : ULift.{u} Q → Join (Discrete PUnit.{u + 1}) (ULift.{u} { q : Q // q ≠ bot }) :=
    fun p ↦ if h : p.down = bot then .left ⟨PUnit.unit⟩ else .right ⟨⟨p.down, h⟩⟩
  let fromQ : ULift.{u} Q ⥤ Join (Discrete PUnit.{u + 1}) (ULift.{u} { q : Q // q ≠ bot }) :=
    { obj := fromQObj
      map := fun {x y} f ↦ by
        have hle : x.down ≤ y.down := ULift.up_le.1 (leOfHom f)
        dsimp only [fromQObj]
        split_ifs with hx hy hy
        · exact ULift.up (𝟙 _)
        · exact PUnit.unit
        · exact (hx (le_antisymm (hy ▸ hle) (hbot x.down))).elim
        · exact ULift.up (homOfLE (ULift.up_le.2 hle))
      map_id := fun _ ↦ joinLeftUnit_hom_subsingleton _ _
      map_comp := fun _ _ ↦ joinLeftUnit_hom_subsingleton _ _ }
  refine { hom := nerveMap toQ, inv := nerveMap fromQ, hom_inv_id := ?_, inv_hom_id := ?_ }
  · rw [nerveMap_comp']
    have h : toQ ⋙ fromQ = 𝟭 _ :=
      CategoryTheory.Functor.ext (fun x ↦ by
        cases x with
        | left u => cases u; dsimp [toQ, fromQ, fromQObj]; rw [dite_eq_left rfl]
        | right p => dsimp [toQ, fromQ, fromQObj]; rw [dite_eq_right p.down.2])
        (fun _ _ _ ↦ joinLeftUnit_hom_subsingleton _ _)
    rw [h, nerveMap_id']
  · rw [nerveMap_comp']
    have h : fromQ ⋙ toQ = 𝟭 _ :=
      CategoryTheory.Functor.ext (fun x ↦ by
        dsimp [toQ, fromQ, fromQObj]
        split_ifs with hx
        · exact ULift.ext hx.symm
        · rfl)
        (fun _ _ _ ↦ Subsingleton.elim _ _)
    rw [h, nerveMap_id']

private def joinSpanNerveIsoSquare :
    nerve (Join SpanPoset.{u} (Discrete PUnit.{u + 1})) ≅ nerve SquarePoset.{u} :=
  joinRemoveTopNerveIso (1, 1) (fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> decide)

private def joinCospanNerveIsoSquare :
    nerve (Join (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≅ nerve SquarePoset.{u} :=
  joinRemoveBotNerveIso (0, 0) (fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> decide)

/-- **HTT §4.4.2.** The canonical isomorphism `(Λ²₀)▷ ≅ Δ[1] ⊗ Δ[1]` sending `0 ↦ (0, 0)`,
`1 ↦ (1, 0)`, `2 ↦ (0, 1)`, and the cone point to `(1, 1)`. -/
def horn20RightConeIsoSquare :
    simplicialJoin (horn 2 (0 : Fin 3) : SSet.{u}) (Δ[0] : SSet.{u}) ≅
      (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  simplicialJoinBifunctor.mapIso (horn20IsoNerveSpan.prod stdZeroIsoNerveDiscretePUnit) ≪≫
    (nerveJoinIso SpanPoset.{u} (Discrete PUnit.{u + 1})).symm ≪≫
    joinSpanNerveIsoSquare ≪≫
    squareIsoNerve.symm

/-- On the base horn `Λ²₀`, `horn20RightConeIsoSquare` agrees with the canonical subposet
inclusion `SpanPoset ↪ SquarePoset` composed with `horn20IsoNerveSpan`. -/
theorem horn20RightConeIsoSquare_hom_inl :
    simplicialJoinInl (horn 2 (0 : Fin 3) : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom =
      horn20IsoNerveSpan.hom ≫
        nerveMap
          { obj := fun p : SpanPoset.{u} ↦ ⟨p.down.1⟩
            map := fun {x y} h ↦ homOfLE (show (⟨x.down.1⟩ : SquarePoset.{u}) ≤ ⟨y.down.1⟩ from
              have hxy : x ≤ y := leOfHom h
              hxy) } := by
  dsimp only [horn20RightConeIsoSquare, joinSpanNerveIsoSquare, joinRemoveTopNerveIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality,
    Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInl _ _), nerveJoinIso_inl',
    nerveMap_comp']
  rfl

/-- On the cone point `Δ[0]`, `horn20RightConeIsoSquare` lands constantly at `(1, 1)`. -/
theorem horn20RightConeIsoSquare_hom_inr :
    simplicialJoinInr (horn 2 (0 : Fin 3) : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom =
      SSet.const ((Functor.const _).obj (⟨(1, 1)⟩ : SquarePoset.{u})) := by
  apply nerve_poset_hom_ext
  intro y
  dsimp only [horn20RightConeIsoSquare, joinSpanNerveIsoSquare, joinRemoveTopNerveIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality,
    Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInr _ _), nerveJoinIso_inr']
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rfl

/-- **HTT §4.4.2.** The canonical isomorphism `(Λ²₂)◁ ≅ Δ[1] ⊗ Δ[1]` sending the cone point to
`(0, 0)`, `0 ↦ (1, 0)`, `1 ↦ (0, 1)`, and `2 ↦ (1, 1)`. -/
def horn22LeftConeIsoSquare :
    simplicialJoin (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ≅
      (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  simplicialJoinBifunctor.mapIso (stdZeroIsoNerveDiscretePUnit.prod horn22IsoNerveCospan) ≪≫
    (nerveJoinIso (Discrete PUnit.{u + 1}) CospanPoset.{u}).symm ≪≫
    joinCospanNerveIsoSquare ≪≫
    squareIsoNerve.symm

/-- **HTT §4.4.2.** A square `σ : Δ[1] ⊗ Δ[1] ⟶ C` in a simplicial set `C` is a pushout
(coCartesian) square if its transport along `(Λ²₀)▷ ≅ Δ[1] ⊗ Δ[1]` is a colimit diagram
(`IsColimitDiagram`). -/
@[expose]
def IsPushoutSquare {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
  IsColimitDiagram (horn20RightConeIsoSquare.hom ≫ σ)

/-- **HTT §4.4.2.** A square `σ : Δ[1] ⊗ Δ[1] ⟶ C` in a simplicial set `C` is a pullback
(Cartesian) square if its transport along `(Λ²₂)◁ ≅ Δ[1] ⊗ Δ[1]` is a limit diagram
(`IsLimitDiagram`). -/
@[expose]
def IsPullbackSquare {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
  IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ σ)

private theorem isPushoutSquare_iff_nerveSpan {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPushoutSquare σ ↔
      IsColimitDiagram ((simplicialJoinBifunctor.map
          (𝟙 (nerve SpanPoset.{u}) ×ₘ stdZeroIsoNerveDiscretePUnit.hom)) ≫
        (nerveJoinIso SpanPoset.{u} (Discrete PUnit.{u + 1})).inv ≫
        joinSpanNerveIsoSquare.hom ≫ squareIsoNerve.inv ≫ σ) := by
  rw [IsPushoutSquare]
  let f : simplicialJoin (nerve SpanPoset.{u}) (Δ[0] : SSet.{u}) ⟶ C :=
    simplicialJoinBifunctor.map (𝟙 (nerve SpanPoset.{u}) ×ₘ stdZeroIsoNerveDiscretePUnit.hom) ≫
      (nerveJoinIso SpanPoset.{u} (Discrete PUnit.{u + 1})).inv ≫
      joinSpanNerveIsoSquare.hom ≫ squareIsoNerve.inv ≫ σ
  rw [isColimitDiagram_iff_of_iso horn20IsoNerveSpan f]
  have heq : simplicialJoinBifunctor.map (horn20IsoNerveSpan.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ f =
      horn20RightConeIsoSquare.hom ≫ σ := by
    dsimp only [f, horn20RightConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Iso.prod_hom]
    simp only [← Category.assoc]
    congr 4
    rw [joinMap_comp, Category.comp_id, Category.id_comp]
    rfl
  rw [heq]

/-! ### Full subposets of `Δ[2] ⊗ Δ[1]` and HTT Lemma 4.4.2.1 -/

/-- The poset `Fin 3 × Fin 2` lifted to `Type u`, whose nerve is `Δ[2] ⊗ Δ[1]`. -/
abbrev PrismPoset : Type u := ULift.{u} (Fin 3 × Fin 2)

/-- Identification `Δ[2] ⊗ Δ[1] ≅ N(Fin 3 × Fin 2)`. -/
@[expose]
def prismIsoNerve : ((Δ[2] : SSet.{u}) ⊗ Δ[1]) ≅ nerve PrismPoset.{u} :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun ⟨x, y⟩ ↦
        { obj := fun k ↦ ⟨(stdSimplex.asOrderHom x k, stdSimplex.asOrderHom y k)⟩
          map := fun {i j} hij ↦ homOfLE
            (show (⟨(stdSimplex.asOrderHom x i, stdSimplex.asOrderHom y i)⟩ : PrismPoset.{u}) ≤
              ⟨(stdSimplex.asOrderHom x j, stdSimplex.asOrderHom y j)⟩ from
              ⟨(stdSimplex.asOrderHom x).monotone (leOfHom hij),
                (stdSimplex.asOrderHom y).monotone (leOfHom hij)⟩) }
      invFun := fun F ↦
        (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun k ↦ (F.obj k).down.1, fun i j hij ↦
            have h : F.obj i ≤ F.obj j := leOfHom (F.map (homOfLE hij))
            h.1⟩),
         stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun k ↦ (F.obj k).down.2, fun i j hij ↦
            have h : F.obj i ≤ F.obj j := leOfHom (F.map (homOfLE hij))
            h.2⟩))
      left_inv := fun ⟨x, y⟩ ↦ Prod.ext (stdSimplex.ext _ _ fun _ ↦ rfl)
        (stdSimplex.ext _ _ fun _ ↦ rfl)
      right_inv := fun F ↦ CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) })
    (fun _ ↦ by ext ⟨x, y⟩ k <;> rfl)

/-- The left square inclusion `Δ[1] ⊗ Δ[1] ⟶ Δ[2] ⊗ Δ[1]` selecting `{0, 1} × {0, 1}`. -/
@[expose]
def leftSquareInclusion : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1] :=
  stdSimplex.δ (2 : Fin 3) ⊗ₘ 𝟙 Δ[1]

/-- The right square inclusion `Δ[1] ⊗ Δ[1] ⟶ Δ[2] ⊗ Δ[1]` selecting `{1, 2} × {0, 1}`. -/
@[expose]
def rightSquareInclusion : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1] :=
  stdSimplex.δ (0 : Fin 3) ⊗ₘ 𝟙 Δ[1]

/-- The outer square inclusion `Δ[1] ⊗ Δ[1] ⟶ Δ[2] ⊗ Δ[1]` selecting `{0, 2} × {0, 1}`. -/
@[expose]
def outerSquareInclusion : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1] :=
  stdSimplex.δ (1 : Fin 3) ⊗ₘ 𝟙 Δ[1]

private abbrev PrismSub (P : Fin 3 × Fin 2 → Prop) : Type u :=
  ULift.{u} { p : Fin 3 × Fin 2 // P p }

private abbrev pAll5 (p : Fin 3 × Fin 2) : Prop := p ≠ (2, 1)
private abbrev pXZX' (p : Fin 3 × Fin 2) : Prop := p = (0, 0) ∨ p = (2, 0) ∨ p = (0, 1)
private abbrev pYZY' (p : Fin 3 × Fin 2) : Prop := p = (1, 0) ∨ p = (2, 0) ∨ p = (1, 1)
private abbrev pXYX' (p : Fin 3 × Fin 2) : Prop := p = (0, 0) ∨ p = (1, 0) ∨ p = (0, 1)
private abbrev pXYX'Y' (p : Fin 3 × Fin 2) : Prop := p.1 ≠ 2
private abbrev pXYZX' (p : Fin 3 × Fin 2) : Prop := p ≠ (1, 1) ∧ p ≠ (2, 1)

private def subIncl {P Q : Fin 3 × Fin 2 → Prop} (h : ∀ p, P p → Q p) :
    PrismSub.{u} P ⥤ PrismSub.{u} Q where
  obj x := ⟨⟨x.down.1, h _ x.down.2⟩⟩
  map f := homOfLE (ULift.up_le.2 (ULift.up_le.1 (leOfHom f)))

private def subToPrism {P : Fin 3 × Fin 2 → Prop} : PrismSub.{u} P ⥤ PrismPoset.{u} where
  obj x := ⟨x.down.1⟩
  map f := homOfLE (ULift.up_le.2 (ULift.up_le.1 (leOfHom f)))

private theorem mono_nerveMap_subIncl {P Q : Fin 3 × Fin 2 → Prop} (h : ∀ p, P p → Q p) :
    Mono (nerveMap (subIncl.{u} h)) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro F G hFG
  refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hk := CategoryTheory.Functor.congr_obj hFG k
  apply ULift.ext; apply Subtype.ext
  exact congrArg (fun u : PrismSub.{u} Q ↦ u.down.1) hk

/-- A right-adjoint inclusion of finite posets induces a right-anodyne nerve map. -/
private theorem isRightAnodyne_of_galoisConnection {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    (L : Q → P) (R : P → Q) (gc : GaloisConnection L R) [Mono (nerveMap gc.monotone_u.functor)] :
    IsRightAnodyne (nerveMap gc.monotone_u.functor) := by
  rw [← isCofinal_iff_isRightAnodyne_of_mono, isCofinal_nerveMap_iff]
  intro q
  let initObj : StructuredArrow q gc.monotone_u.functor :=
    StructuredArrow.mk (homOfLE (gc.le_u_l q))
  have hinit : Limits.IsInitial initObj :=
    Limits.IsInitial.ofUniqueHom
      (fun X ↦ StructuredArrow.homMk (homOfLE ((gc q X.right).2 (leOfHom X.hom)))
        (Subsingleton.elim _ _))
      (fun _ _ ↦ by ext; exact Subsingleton.elim _ _)
  exact isWeaklyContractible_nerve_of_isInitial hinit

private def yzy'LeftObj (p : Fin 3 × Fin 2) : Fin 3 × Fin 2 :=
  if p = (0, 0) then (1, 0)
  else if p = (1, 0) then (1, 0)
  else if p = (2, 0) then (2, 0)
  else (1, 1)

private theorem yzy'LeftObj_mem : ∀ p : Fin 3 × Fin 2, pYZY' (yzy'LeftObj p) := by decide

private theorem yzy'LeftObj_gc :
    ∀ p q : Fin 3 × Fin 2, pAll5 p → pYZY' q → (yzy'LeftObj p ≤ q ↔ p ≤ q) := by decide

private theorem pYZY'_imp_pAll5 : ∀ p : Fin 3 × Fin 2, pYZY' p → pAll5 p := by decide

/-- The inclusion `D({y, z, y'}) ↪ D({x, y, z, x', y'})` is right anodyne. -/
private theorem isRightAnodyne_yzy'_all5 :
    IsRightAnodyne (nerveMap (subIncl.{u} (P := pYZY') (Q := pAll5) pYZY'_imp_pAll5)) := by
  let incl : PrismSub.{u} pYZY' → PrismSub.{u} pAll5 :=
    fun x ↦ ⟨⟨x.down.1, pYZY'_imp_pAll5 _ x.down.2⟩⟩
  let L : PrismSub.{u} pAll5 → PrismSub.{u} pYZY' :=
    fun x ↦ ⟨⟨yzy'LeftObj x.down.1, yzy'LeftObj_mem x.down.1⟩⟩
  have gc : GaloisConnection L incl := fun x y ↦
    yzy'LeftObj_gc x.down.1 y.down.1 x.down.2 y.down.2
  have : Mono (nerveMap gc.monotone_u.functor) := mono_nerveMap_subIncl pYZY'_imp_pAll5
  exact isRightAnodyne_of_galoisConnection L incl gc

private def xzx'LeftObj (p : Fin 3 × Fin 2) : Fin 3 × Fin 2 :=
  if p = (0, 0) then (0, 0)
  else if p = (0, 1) then (0, 1)
  else (2, 0)

private theorem xzx'LeftObj_mem : ∀ p : Fin 3 × Fin 2, pXZX' (xzx'LeftObj p) := by decide

private theorem xzx'LeftObj_gc :
    ∀ p q : Fin 3 × Fin 2, pXYZX' p → pXZX' q → (xzx'LeftObj p ≤ q ↔ p ≤ q) := by decide

private theorem pXZX'_imp_pXYZX' : ∀ p : Fin 3 × Fin 2, pXZX' p → pXYZX' p := by decide

/-- The inclusion `D({x, z, x'}) ↪ D({x, y, z, x'})` is right anodyne. -/
private theorem isRightAnodyne_xzx'_xyzx' :
    IsRightAnodyne (nerveMap (subIncl.{u} (P := pXZX') (Q := pXYZX') pXZX'_imp_pXYZX')) := by
  let incl : PrismSub.{u} pXZX' → PrismSub.{u} pXYZX' :=
    fun x ↦ ⟨⟨x.down.1, pXZX'_imp_pXYZX' _ x.down.2⟩⟩
  let L : PrismSub.{u} pXYZX' → PrismSub.{u} pXZX' :=
    fun x ↦ ⟨⟨xzx'LeftObj x.down.1, xzx'LeftObj_mem x.down.1⟩⟩
  have gc : GaloisConnection L incl := fun x y ↦
    xzx'LeftObj_gc x.down.1 y.down.1 x.down.2 y.down.2
  have : Mono (nerveMap gc.monotone_u.functor) := mono_nerveMap_subIncl pXZX'_imp_pXYZX'
  exact isRightAnodyne_of_galoisConnection L incl gc

private theorem pXYX'_imp_pXYX'Y' : ∀ p : Fin 3 × Fin 2, pXYX' p → pXYX'Y' p := by decide
private theorem pXYX'_imp_pXYZX' : ∀ p : Fin 3 × Fin 2, pXYX' p → pXYZX' p := by decide
private theorem pXYX'Y'_imp_pAll5 : ∀ p : Fin 3 × Fin 2, pXYX'Y' p → pAll5 p := by decide
private theorem pXYZX'_imp_pAll5 : ∀ p : Fin 3 × Fin 2, pXYZX' p → pAll5 p := by decide
private theorem pXZX'_imp_pAll5 : ∀ p : Fin 3 × Fin 2, pXZX' p → pAll5 p := by decide
private theorem pAll5_of_ne_z : ∀ p : Fin 3 × Fin 2, pAll5 p → p ≠ (2, 0) → pXYX'Y' p := by decide
private theorem pXYX'_of_inter : ∀ p : Fin 3 × Fin 2, pXYX'Y' p → pXYZX' p → pXYX' p := by decide

private theorem castSucc_mem_pXYX' :
    ∀ p : Fin 2 × Fin 2, p ≠ (1, 1) → pXYX' (Fin.castSucc p.1, p.2) := by decide
private theorem castSucc_mem_pXYX'Y' :
    ∀ p : Fin 2 × Fin 2, pXYX'Y' (Fin.castSucc p.1, p.2) := by decide
private theorem invLeft_ne11 :
    ∀ p : Fin 3 × Fin 2, pXYX' p → (if p.1 = 0 then (0 : Fin 2) else 1, p.2) ≠ (1, 1) := by decide
private theorem invLeft_left_inv :
    ∀ p : Fin 2 × Fin 2, (if Fin.castSucc p.1 = 0 then (0 : Fin 2) else 1, p.2) = p := by decide
private theorem invLeft_right_inv :
    ∀ p : Fin 3 × Fin 2, pXYX'Y' p → (Fin.castSucc (if p.1 = 0 then (0 : Fin 2) else 1), p.2) = p := by
  decide
private theorem succ_mem_pYZY' :
    ∀ p : Fin 2 × Fin 2, p ≠ (1, 1) → pYZY' (Fin.succ p.1, p.2) := by decide
private theorem invRight_ne11 :
    ∀ p : Fin 3 × Fin 2, pYZY' p → (if p.1 = 1 then (0 : Fin 2) else 1, p.2) ≠ (1, 1) := by decide
private theorem invRight_left_inv :
    ∀ p : Fin 2 × Fin 2, (if Fin.succ p.1 = 1 then (0 : Fin 2) else 1, p.2) = p := by decide
private theorem invRight_right_inv :
    ∀ p : Fin 3 × Fin 2, pYZY' p → (Fin.succ (if p.1 = 1 then (0 : Fin 2) else 1), p.2) = p := by
  decide
private theorem succAbove1_mem_pXZX' :
    ∀ p : Fin 2 × Fin 2, p ≠ (1, 1) → pXZX' (Fin.succAbove (1 : Fin 3) p.1, p.2) := by decide
private theorem invOuter_ne11 :
    ∀ p : Fin 3 × Fin 2, pXZX' p → (if p.1 = 0 then (0 : Fin 2) else 1, p.2) ≠ (1, 1) := by decide
private theorem invOuter_left_inv :
    ∀ p : Fin 2 × Fin 2, (if Fin.succAbove (1 : Fin 3) p.1 = 0 then (0 : Fin 2) else 1, p.2) = p := by
  decide
private theorem invOuter_right_inv :
    ∀ p : Fin 3 × Fin 2, pXZX' p →
      (Fin.succAbove (1 : Fin 3) (if p.1 = 0 then (0 : Fin 2) else 1), p.2) = p := by
  decide

private def joinAll5NerveIsoPrism :
    nerve (Join (PrismSub.{u} pAll5) (Discrete PUnit.{u + 1})) ≅ nerve PrismPoset.{u} :=
  joinRemoveTopNerveIso (2, 1) (fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> decide)

/-- Strict isomorphism `nerve (PrismSub pAll5) ⋆ Δ[0] ≅ nerve PrismPoset`. -/
private def all5RightConeIsoPrism :
    simplicialJoin (nerve (PrismSub.{u} pAll5)) (Δ[0] : SSet.{u}) ≅ nerve PrismPoset.{u} :=
  simplicialJoinBifunctor.mapIso ((Iso.refl _).prod stdZeroIsoNerveDiscretePUnit) ≪≫
    (nerveJoinIso (PrismSub.{u} pAll5) (Discrete PUnit.{u + 1})).symm ≪≫
    joinAll5NerveIsoPrism

private theorem all5RightConeIsoPrism_inl :
    simplicialJoinInl (nerve (PrismSub.{u} pAll5)) (Δ[0] : SSet.{u}) ≫
        all5RightConeIsoPrism.hom =
      nerveMap subToPrism := by
  dsimp only [all5RightConeIsoPrism, joinAll5NerveIsoPrism, joinRemoveTopNerveIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Iso.refl_hom, ← Category.assoc, ← Category.assoc,
    simplicialJoinInl_naturality, Category.id_comp, nerveJoinIso_inl', nerveMap_comp']
  rfl

private theorem all5RightConeIsoPrism_inr :
    simplicialJoinInr (nerve (PrismSub.{u} pAll5)) (Δ[0] : SSet.{u}) ≫
        all5RightConeIsoPrism.hom =
      stdZeroIsoNerveDiscretePUnit.hom ≫
        nerveMap (Join.inclRight (PrismSub.{u} pAll5) (Discrete PUnit.{u + 1})) ≫
        joinAll5NerveIsoPrism.hom := by
  dsimp only [all5RightConeIsoPrism, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Iso.refl_hom, ← Category.assoc, ← Category.assoc,
    simplicialJoinInr_naturality, Category.assoc, Category.assoc,
    ← Category.assoc (simplicialJoinInr _ _), nerveJoinIso_inr']

/-- Helper: transport `prismIsoNerve` along `δ k ⊗ₘ 𝟙` to a poset functor `SquarePoset ⥤ PrismPoset`. -/
private def squareFaceFunctor (k : Fin 3) : SquarePoset.{u} ⥤ PrismPoset.{u} where
  obj p := ⟨(k.succAbove p.down.1, p.down.2)⟩
  map {x y} f :=
    have h : x.down ≤ y.down := ULift.up_le.1 (leOfHom f)
    homOfLE (show (⟨(k.succAbove x.down.1, x.down.2)⟩ : PrismPoset.{u}) ≤
      ⟨(k.succAbove y.down.1, y.down.2)⟩ from
      ULift.up_le.2 ⟨Fin.succAbove_le_succAbove_iff.2 h.1, h.2⟩)

private theorem squareFace_prismIsoNerve (k : Fin 3) :
    (stdSimplex.δ k ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ prismIsoNerve.hom =
      squareIsoNerve.hom ≫ nerveMap (squareFaceFunctor k) := by
  apply nerve_poset_hom_ext
  intro x
  obtain ⟨x₁, x₂⟩ := x
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rfl

/-- **HTT Lemma 4.4.2.1.** Let `C` be an ∞-category and `σ : Δ[2] ⊗ Δ[1] ⟶ C` be a pasting
diagram of two squares. If the left square is a pushout in `C`, then the right square is a pushout
in `C` if and only if the outer square is a pushout in `C`. -/
theorem isPushoutSquare_right_iff_outer_of_left {C : SSet.{u}} [C.Quasicategory]
    (σ : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hleft : IsPushoutSquare (leftSquareInclusion ≫ σ)) :
    IsPushoutSquare (rightSquareInclusion ≫ σ) ↔
      IsPushoutSquare (outerSquareInclusion ≫ σ) := by
  let τ : nerve PrismPoset.{u} ⟶ C := prismIsoNerve.inv ≫ σ
  let qAll5 : nerve (PrismSub.{u} pAll5) ⟶ C := nerveMap subToPrism ≫ τ
  let qXZX' : nerve (PrismSub.{u} pXZX') ⟶ C := nerveMap subToPrism ≫ τ
  let qYZY' : nerve (PrismSub.{u} pYZY') ⟶ C := nerveMap subToPrism ≫ τ
  let qXYX' : nerve (PrismSub.{u} pXYX') ⟶ C := nerveMap subToPrism ≫ τ
  let qXYX'Y' : nerve (PrismSub.{u} pXYX'Y') ⟶ C := nerveMap subToPrism ≫ τ
  let qXYZX' : nerve (PrismSub.{u} pXYZX') ⟶ C := nerveMap subToPrism ≫ τ
  let iXYX'_XYX'Y' : nerve (PrismSub.{u} pXYX') ⟶ nerve (PrismSub.{u} pXYX'Y') :=
    nerveMap (subIncl pXYX'_imp_pXYX'Y')
  let iXYX'_XYZX' : nerve (PrismSub.{u} pXYX') ⟶ nerve (PrismSub.{u} pXYZX') :=
    nerveMap (subIncl pXYX'_imp_pXYZX')
  let iXYX'Y'_All5 : nerve (PrismSub.{u} pXYX'Y') ⟶ nerve (PrismSub.{u} pAll5) :=
    nerveMap (subIncl pXYX'Y'_imp_pAll5)
  let iXYZX'_All5 : nerve (PrismSub.{u} pXYZX') ⟶ nerve (PrismSub.{u} pAll5) :=
    nerveMap (subIncl pXYZX'_imp_pAll5)
  let iXZX'_XYZX' : nerve (PrismSub.{u} pXZX') ⟶ nerve (PrismSub.{u} pXYZX') :=
    nerveMap (subIncl pXZX'_imp_pXYZX')
  let iXZX'_All5 : nerve (PrismSub.{u} pXZX') ⟶ nerve (PrismSub.{u} pAll5) :=
    nerveMap (subIncl pXZX'_imp_pAll5)
  let iYZY'_All5 : nerve (PrismSub.{u} pYZY') ⟶ nerve (PrismSub.{u} pAll5) :=
    nerveMap (subIncl pYZY'_imp_pAll5)
  have hw : CommSq iXYX'_XYX'Y' iXYX'_XYZX' iXYX'Y'_All5 iXYZX'_All5 := ⟨by
    dsimp only [iXYX'_XYX'Y', iXYX'_XYZX', iXYX'Y'_All5, iXYZX'_All5]
    rw [nerveMap_comp', nerveMap_comp']
    rfl⟩
  have : Mono iXYX'Y'_All5 := mono_nerveMap_subIncl _
  have : Mono iXYZX'_All5 := mono_nerveMap_subIncl _
  have : Mono (iXYX'_XYX'Y' ≫ iXYX'Y'_All5) := by
    have : Mono iXYX'_XYX'Y' := mono_nerveMap_subIncl _
    infer_instance
  have hsup : SSet.Subcomplex.range iXYX'Y'_All5 ⊔ SSet.Subcomplex.range iXYZX'_All5 = ⊤ := by
    ext d F
    constructor
    · intro _; trivial
    · intro _
      change F ∈ Set.range (iXYX'Y'_All5.app d) ∨ F ∈ Set.range (iXYZX'_All5.app d)
      by_cases hz : ∃ k, (F.obj k).down.1 = (2, 0)
      · right
        obtain ⟨k₀, hk₀⟩ := hz
        refine ⟨{ obj := fun k ↦ ⟨⟨(F.obj k).down.1, by
                    refine ⟨?_, (F.obj k).down.2⟩
                    intro h11
                    rcases le_total k k₀ with hle | hle
                    · have h : (F.obj k).down.1 ≤ (F.obj k₀).down.1 :=
                        ULift.up_le.1 (leOfHom (F.map (homOfLE hle)))
                      rw [h11, hk₀] at h
                      exact absurd h (by decide)
                    · have h : (F.obj k₀).down.1 ≤ (F.obj k).down.1 :=
                        ULift.up_le.1 (leOfHom (F.map (homOfLE hle)))
                      rw [h11, hk₀] at h
                      exact absurd h (by decide)⟩⟩
                  map := fun f ↦ homOfLE (ULift.up_le.2 (ULift.up_le.1 (leOfHom (F.map f)))) },
          CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)⟩
      · left
        refine ⟨{ obj := fun k ↦ ⟨⟨(F.obj k).down.1,
                    pAll5_of_ne_z _ (F.obj k).down.2 (fun h ↦ hz ⟨k, h⟩)⟩⟩
                  map := fun f ↦ homOfLE (ULift.up_le.2 (ULift.up_le.1 (leOfHom (F.map f)))) },
          CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)⟩
  have hinf : SSet.Subcomplex.range iXYX'Y'_All5 ⊓ SSet.Subcomplex.range iXYZX'_All5 =
      SSet.Subcomplex.range (iXYX'_XYX'Y' ≫ iXYX'Y'_All5) := by
    ext d F
    change (F ∈ Set.range (iXYX'Y'_All5.app d) ∧ F ∈ Set.range (iXYZX'_All5.app d)) ↔
      F ∈ Set.range ((iXYX'_XYX'Y' ≫ iXYX'Y'_All5).app d)
    constructor
    · rintro ⟨⟨F₁, hF₁⟩, ⟨F₂, hF₂⟩⟩
      refine ⟨{ obj := fun k ↦ ⟨⟨(F.obj k).down.1, by
                  have h1 : pXYX'Y' (F.obj k).down.1 := by
                    have hk := congrArg (fun u : PrismSub.{u} pAll5 ↦ u.down.1)
                      (CategoryTheory.Functor.congr_obj hF₁ k)
                    rw [← hk]; exact (F₁.obj k).down.2
                  have h2 : pXYZX' (F.obj k).down.1 := by
                    have hk := congrArg (fun u : PrismSub.{u} pAll5 ↦ u.down.1)
                      (CategoryTheory.Functor.congr_obj hF₂ k)
                    rw [← hk]; exact (F₂.obj k).down.2
                  exact pXYX'_of_inter _ h1 h2⟩⟩
                map := fun f ↦ homOfLE (ULift.up_le.2 (ULift.up_le.1 (leOfHom (F.map f)))) },
        CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)⟩
    · rintro ⟨G, rfl⟩
      exact ⟨⟨iXYX'_XYX'Y'.app d G, rfl⟩,
        ⟨iXYX'_XYZX'.app d G,
          CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)⟩⟩
  have hleft_tf : trivialKanFibrations (simplicialUndercategoryChange (r := qXYX') qXYX'Y'
      iXYX'_XYX'Y' (𝟙 C) (by
        rw [Category.comp_id]; dsimp only [qXYX', qXYX'Y', iXYX'_XYX'Y']
        rw [← Category.assoc, nerveMap_comp']; rfl)) := by
    rw [isPushoutSquare_iff_nerveSpan, isColimitDiagram_iff_trivialKanFibrations_restrict] at hleft
    let eSpan : SpanPoset.{u} ≃o PrismSub.{u} pXYX' :=
      { toFun := fun ⟨⟨p, h⟩⟩ ↦ ⟨⟨(Fin.castSucc p.1, p.2), castSucc_mem_pXYX' p h⟩⟩
        invFun := fun ⟨⟨p, h⟩⟩ ↦ ⟨⟨(if p.1 = 0 then 0 else 1, p.2), invLeft_ne11 p h⟩⟩
        left_inv := fun ⟨⟨p, _⟩⟩ ↦ by
          apply ULift.ext; apply Subtype.ext; exact invLeft_left_inv p
        right_inv := fun ⟨⟨p, h⟩⟩ ↦ by
          apply ULift.ext; apply Subtype.ext; exact invLeft_right_inv p (pXYX'_imp_pXYX'Y' p h)
        map_rel_iff' := by
          rintro ⟨⟨⟨a, b⟩, ha⟩⟩ ⟨⟨⟨c, d⟩, hc⟩⟩
          change (Fin.castSucc a, b) ≤ (Fin.castSucc c, d) ↔ (a, b) ≤ (c, d)
          fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide }
    let eSq : SquarePoset.{u} ≃o PrismSub.{u} pXYX'Y' :=
      { toFun := fun ⟨p⟩ ↦ ⟨⟨(Fin.castSucc p.1, p.2), castSucc_mem_pXYX'Y' p⟩⟩
        invFun := fun ⟨⟨p, _⟩⟩ ↦ ⟨(if p.1 = 0 then 0 else 1, p.2)⟩
        left_inv := fun ⟨p⟩ ↦ by apply ULift.ext; exact invLeft_left_inv p
        right_inv := fun ⟨⟨p, h⟩⟩ ↦ by
          apply ULift.ext; apply Subtype.ext; exact invLeft_right_inv p h
        map_rel_iff' := by
          rintro ⟨⟨a, b⟩⟩ ⟨⟨c, d⟩⟩
          change (Fin.castSucc a, b) ≤ (Fin.castSucc c, d) ↔ (a, b) ≤ (c, d)
          fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide }
    let fLeft : simplicialJoin (nerve SpanPoset.{u}) (Δ[0] : SSet.{u}) ⟶ C :=
      simplicialJoinBifunctor.map (𝟙 (nerve SpanPoset.{u}) ×ₘ stdZeroIsoNerveDiscretePUnit.hom) ≫
        (nerveJoinIso SpanPoset.{u} (Discrete PUnit.{u + 1})).inv ≫
        joinSpanNerveIsoSquare.hom ≫ squareIsoNerve.inv ≫ leftSquareInclusion ≫ σ
    let αLeft : simplicialJoin (nerve SpanPoset.{u}) (Δ[0] : SSet.{u}) ≅
        nerve (PrismSub.{u} pXYX'Y') :=
      simplicialJoinBifunctor.mapIso ((Iso.refl _).prod stdZeroIsoNerveDiscretePUnit) ≪≫
        (nerveJoinIso SpanPoset.{u} (Discrete PUnit.{u + 1})).symm ≪≫
        joinSpanNerveIsoSquare ≪≫ nerveIsoOfOrderIso eSq
    have hfLeft : αLeft.hom ≫ qXYX'Y' = fLeft := by
      dsimp only [αLeft, fLeft, qXYX'Y', τ, leftSquareInclusion]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
        Category.assoc]
      congr 3
      have hsq : squareIsoNerve.inv ≫ (stdSimplex.δ (2 : Fin 3) ⊗ₘ 𝟙 Δ[1]) =
          nerveMap (squareFaceFunctor 2) ≫ prismIsoNerve.inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, ← squareFace_prismIsoNerve 2, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      rw [← Category.assoc (squareIsoNerve.inv), hsq, Category.assoc,
        ← Category.assoc (nerveIsoOfOrderIso eSq).hom]
      congr 2
      dsimp only [nerveIsoOfOrderIso]
      rw [nerveMap_comp']
      congr 1
      refine CategoryTheory.Functor.ext (fun ⟨⟨a, b⟩⟩ ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      apply ULift.ext; apply Prod.ext
      · exact (congrFun Fin.succAbove_last a).symm
      · rfl
    have hcomm_left : simplicialJoinInl (nerve SpanPoset.{u}) (Δ[0] : SSet.{u}) ≫ αLeft.hom =
        (nerveIsoOfOrderIso eSpan).hom ≫ iXYX'_XYX'Y' := by
      have hl : simplicialJoinInl (nerve SpanPoset.{u}) (Δ[0] : SSet.{u}) ≫ αLeft.hom =
          nerveMap (Join.inclLeft SpanPoset.{u} (Discrete PUnit.{u + 1})) ≫
            joinSpanNerveIsoSquare.hom ≫ (nerveIsoOfOrderIso eSq).hom := by
        dsimp only [αLeft, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
        rw [Iso.prod_hom, Iso.refl_hom, ← Category.assoc, ← Category.assoc, ← Category.assoc,
          simplicialJoinInl_naturality, Category.id_comp, nerveJoinIso_inl', Category.assoc]
      rw [hl]
      apply nerve_poset_hom_ext
      intro x
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      rfl
    have hfLeft_inl : (nerveIsoOfOrderIso eSpan).hom ≫ qXYX' =
        simplicialJoinInl (nerve SpanPoset.{u}) Δ[0] ≫ fLeft := by
      calc (nerveIsoOfOrderIso eSpan).hom ≫ qXYX'
          = (nerveIsoOfOrderIso eSpan).hom ≫ iXYX'_XYX'Y' ≫ qXYX'Y' := rfl
        _ = (simplicialJoinInl (nerve SpanPoset.{u}) Δ[0] ≫ αLeft.hom) ≫ qXYX'Y' := by
            rw [← Category.assoc, hcomm_left]
        _ = simplicialJoinInl (nerve SpanPoset.{u}) Δ[0] ≫ fLeft := by
            rw [Category.assoc, hfLeft]
    let aIso := simplicialUndercategoryIsoOfIso αLeft (r := fLeft) hfLeft
    let bIso := simplicialUndercategoryIsoOfIso (nerveIsoOfOrderIso eSpan)
      (r := simplicialJoinInl _ _ ≫ fLeft) hfLeft_inl
    let arrIso : Arrow.mk (simplicialUndercategoryChange (r := qXYX') qXYX'Y' iXYX'_XYX'Y'
        (𝟙 C) (by
          rw [Category.comp_id]
          dsimp only [qXYX', qXYX'Y', iXYX'_XYX'Y']
          rw [← Category.assoc, nerveMap_comp']
          rfl)) ≅
        Arrow.mk (simplicialUndercategoryChange (r := simplicialJoinInl _ _ ≫ fLeft) fLeft
          (simplicialJoinInl (nerve SpanPoset.{u}) Δ[0]) (𝟙 C) (by simp)) :=
      Arrow.isoMk aIso bIso (by
        apply Yoneda.fullyFaithful.map_injective; ext T x
        change (x ≫ aIso.hom) ≫ _ = (x ≫ _) ≫ bIso.hom
        apply (simplicialUndercategoryHomEquiv _ T.unop).injective; apply Subtype.ext
        simp only [aIso, bIso, simplicialUndercategoryIsoOfIso, Arrow.mk_hom,
          simplicialUndercategoryHomEquiv_change, Category.comp_id,
          ← Category.assoc, joinMap_comp, hcomm_left])
    exact (trivialKanFibrations_arrow_iso arrIso).2 hleft
  have hpb := isPullback_simplicialUndercategoryChange_of_isPushout hw hsup hinf qAll5
  have hAll5_XYZX'_tf : trivialKanFibrations
      (simplicialUndercategoryChange (r := qXYZX') qAll5 iXYZX'_All5 (𝟙 C) (by
        rw [Category.comp_id]; dsimp only [qXYZX', qAll5, iXYZX'_All5]
        rw [← Category.assoc, nerveMap_comp']; rfl)) := by
    have hq1 : iXYX'Y'_All5 ≫ qAll5 = qXYX'Y' := by
      dsimp only [iXYX'Y'_All5, qAll5, qXYX'Y']; rw [← Category.assoc, nerveMap_comp']; rfl
    have hq2 : iXYZX'_All5 ≫ qAll5 = qXYZX' := by
      dsimp only [iXYZX'_All5, qAll5, qXYZX']; rw [← Category.assoc, nerveMap_comp']; rfl
    have hq3 : (iXYX'_XYX'Y' ≫ iXYX'Y'_All5) ≫ qAll5 = qXYX' := by
      dsimp only [iXYX'_XYX'Y', iXYX'Y'_All5, qAll5, qXYX']
      rw [← Category.assoc, ← Category.assoc, nerveMap_comp', nerveMap_comp']; rfl
    have htf' : trivialKanFibrations
        (simplicialUndercategoryChange (r := (iXYX'_XYX'Y' ≫ iXYX'Y'_All5) ≫ qAll5)
          (iXYX'Y'_All5 ≫ qAll5) iXYX'_XYX'Y' (𝟙 C) (by simp)) :=
      (trivialKanFibrations_undercategoryChange_eq hq1.symm hq3.symm iXYX'_XYX'Y' _ _).1 hleft_tf
    have hpb_tf := trivialKanFibrations_of_isPullback hpb htf'
    exact (trivialKanFibrations_undercategoryChange_eq rfl hq2 iXYZX'_All5 _ _).1 hpb_tf
  let φ := simplicialUndercategoryChange (r := qXZX') qAll5 iXZX'_All5 (𝟙 C) (by
    rw [Category.comp_id]; dsimp only [qXZX', qAll5, iXZX'_All5]
    rw [← Category.assoc, nerveMap_comp']; rfl)
  let ψ := simplicialUndercategoryChange (r := qYZY') qAll5 iYZY'_All5 (𝟙 C) (by
    rw [Category.comp_id]; dsimp only [qYZY', qAll5, iYZY'_All5]
    rw [← Category.assoc, nerveMap_comp']; rfl)
  have hφ_tf : trivialKanFibrations φ := by
    let φ₁ := simplicialUndercategoryChange (r := qXYZX') qAll5 iXYZX'_All5 (𝟙 C) (by
      rw [Category.comp_id]; dsimp only [qXYZX', qAll5, iXYZX'_All5]
      rw [← Category.assoc, nerveMap_comp']; rfl)
    let φ₂ := simplicialUndercategoryChange (r := qXZX') qXYZX' iXZX'_XYZX' (𝟙 C) (by
      rw [Category.comp_id]; dsimp only [qXZX', qXYZX', iXZX'_XYZX']
      rw [← Category.assoc, nerveMap_comp']; rfl)
    have hφ_eq : φ = φ₁ ≫ φ₂ := by
      have hi : iXZX'_XYZX' ≫ iXYZX'_All5 = iXZX'_All5 := by
        dsimp only [iXZX'_All5, iXZX'_XYZX', iXYZX'_All5]
        rw [nerveMap_comp']; rfl
      apply Yoneda.fullyFaithful.map_injective; ext T x
      change x ≫ φ = (x ≫ φ₁) ≫ φ₂
      apply (simplicialUndercategoryHomEquiv qXZX' T.unop).injective; apply Subtype.ext
      simp only [φ, φ₁, φ₂, simplicialUndercategoryHomEquiv_change, Category.comp_id,
        ← Category.assoc, joinMap_comp, hi]
    have hφ₂_tf : trivialKanFibrations φ₂ := by
      have hq : iXZX'_XYZX' ≫ qXYZX' = qXZX' := by
        dsimp only [iXZX'_XYZX', qXYZX', qXZX']; rw [← Category.assoc, nerveMap_comp']; rfl
      exact (trivialKanFibrations_undercategoryChange_eq rfl hq iXZX'_XYZX' _ _).1
        (trivialKanFibrations_simplicialUndercategoryRestrict iXZX'_XYZX'
          isRightAnodyne_xzx'_xyzx' qXYZX')
    rw [hφ_eq]
    exact MorphismProperty.comp_mem (trivialKanFibrations : MorphismProperty SSet.{u})
      φ₁ φ₂ hAll5_XYZX'_tf hφ₂_tf
  have hψ_tf : trivialKanFibrations ψ := by
    have hq : iYZY'_All5 ≫ qAll5 = qYZY' := by
      dsimp only [iYZY'_All5, qAll5, qYZY']; rw [← Category.assoc, nerveMap_comp']; rfl
    exact (trivialKanFibrations_undercategoryChange_eq rfl hq iYZY'_All5 _ _).1
      (trivialKanFibrations_simplicialUndercategoryRestrict iYZY'_All5
        isRightAnodyne_yzy'_all5 qAll5)
  have hall5_inl : simplicialJoinInl (nerve (PrismSub.{u} pAll5)) (Δ[0] : SSet.{u}) ≫
      all5RightConeIsoPrism.hom ≫ τ = qAll5 := by
    rw [← Category.assoc, all5RightConeIsoPrism_inl]
  let σtilde : (simplicialUndercategory qAll5) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv qAll5).symm ⟨all5RightConeIsoPrism.hom ≫ τ, hall5_inl⟩
  have hright_iff : IsPushoutSquare (rightSquareInclusion ≫ σ) ↔
      IsInitial (simplicialUndercategory qYZY') (ψ.app (op ⦋0⦌) σtilde) := by
    rw [isPushoutSquare_iff_nerveSpan]
    let eSpanR : SpanPoset.{u} ≃o PrismSub.{u} pYZY' :=
      { toFun := fun ⟨⟨p, h⟩⟩ ↦ ⟨⟨(Fin.succ p.1, p.2), succ_mem_pYZY' p h⟩⟩
        invFun := fun ⟨⟨p, h⟩⟩ ↦ ⟨⟨(if p.1 = 1 then 0 else 1, p.2), invRight_ne11 p h⟩⟩
        left_inv := fun ⟨⟨p, _⟩⟩ ↦ by
          apply ULift.ext; apply Subtype.ext; exact invRight_left_inv p
        right_inv := fun ⟨⟨p, h⟩⟩ ↦ by
          apply ULift.ext; apply Subtype.ext; exact invRight_right_inv p h
        map_rel_iff' := by
          rintro ⟨⟨⟨a, b⟩, ha⟩⟩ ⟨⟨⟨c, d⟩, hc⟩⟩
          change (Fin.succ a, b) ≤ (Fin.succ c, d) ↔ (a, b) ≤ (c, d)
          fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide }
    let fYZY' : simplicialJoin (nerve (PrismSub.{u} pYZY')) (Δ[0] : SSet.{u}) ⟶ C :=
      simplicialJoinBifunctor.map (iYZY'_All5 ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        all5RightConeIsoPrism.hom ≫ τ
    have hfYZY'_inl : simplicialJoinInl (nerve (PrismSub.{u} pYZY')) (Δ[0] : SSet.{u}) ≫
        fYZY' = qYZY' := by
      dsimp only [fYZY']
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hall5_inl]
      dsimp only [iYZY'_All5, qAll5, qYZY']
      rw [← Category.assoc, nerveMap_comp']; rfl
    have hψ_val : ψ.app (op ⦋0⦌) σtilde =
        (simplicialUndercategoryVertexEquiv qYZY').symm ⟨fYZY', hfYZY'_inl⟩ := by
      apply SSet.yonedaEquiv.symm.injective
      apply (simplicialUndercategoryHomEquiv qYZY' Δ[0]).injective
      apply Subtype.ext
      have hcomp : SSet.yonedaEquiv.symm (ψ.app (op ⦋0⦌) σtilde) = SSet.yonedaEquiv.symm σtilde ≫ ψ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hrhs : SSet.yonedaEquiv.symm ((simplicialUndercategoryVertexEquiv qYZY').symm ⟨fYZY', hfYZY'_inl⟩) =
          (simplicialUndercategoryHomEquiv qYZY' Δ[0]).symm ⟨fYZY', hfYZY'_inl⟩ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact simplicialUndercategoryVertexEquiv_symm_apply qYZY' ⟨fYZY', hfYZY'_inl⟩
      have hσt : SSet.yonedaEquiv.symm σtilde =
          (simplicialUndercategoryHomEquiv qAll5 Δ[0]).symm ⟨all5RightConeIsoPrism.hom ≫ τ, hall5_inl⟩ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact simplicialUndercategoryVertexEquiv_symm_apply qAll5 ⟨all5RightConeIsoPrism.hom ≫ τ, hall5_inl⟩
      rw [hcomp, hrhs, Equiv.apply_symm_apply, simplicialUndercategoryHomEquiv_change,
        Category.comp_id, hσt, Equiv.apply_symm_apply]
    rw [hψ_val]
    have hcompR : simplicialJoinBifunctor.map
        ((nerveIsoOfOrderIso eSpanR).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ fYZY' =
        simplicialJoinBifunctor.map (𝟙 (nerve SpanPoset.{u}) ×ₘ stdZeroIsoNerveDiscretePUnit.hom) ≫
          (nerveJoinIso SpanPoset.{u} (Discrete PUnit.{u + 1})).inv ≫
          joinSpanNerveIsoSquare.hom ≫ squareIsoNerve.inv ≫ rightSquareInclusion ≫ σ := by
      dsimp only [fYZY', rightSquareInclusion, τ]
      have hsq : squareIsoNerve.inv ≫ (stdSimplex.δ (0 : Fin 3) ⊗ₘ 𝟙 Δ[1]) =
          nerveMap (squareFaceFunctor 0) ≫ prismIsoNerve.inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, ← squareFace_prismIsoNerve 0, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      rw [← Category.assoc (squareIsoNerve.inv), hsq, Category.assoc]
      simp only [← Category.assoc]
      congr 2
      apply nerve_poset_join_hom_ext
      · intro x
        have hl1 : simplicialJoinInl (nerve SpanPoset.{u}) (Δ[0] : SSet.{u}) ≫
            simplicialJoinBifunctor.map ((nerveIsoOfOrderIso eSpanR).hom ×ₘ 𝟙 Δ[0]) ≫
            simplicialJoinBifunctor.map (iYZY'_All5 ×ₘ 𝟙 Δ[0]) ≫ all5RightConeIsoPrism.hom =
            (nerveIsoOfOrderIso eSpanR).hom ≫ iYZY'_All5 ≫ nerveMap subToPrism := by
          rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
            ← Category.assoc _ (simplicialJoinBifunctor.map (iYZY'_All5 ×ₘ 𝟙 Δ[0])),
            simplicialJoinInl_naturality, Category.assoc, all5RightConeIsoPrism_inl]
        have hl2 : simplicialJoinInl (nerve SpanPoset.{u}) (Δ[0] : SSet.{u}) ≫
            simplicialJoinBifunctor.map (𝟙 (nerve SpanPoset.{u}) ×ₘ stdZeroIsoNerveDiscretePUnit.hom) ≫
            (nerveJoinIso SpanPoset.{u} (Discrete PUnit.{u + 1})).inv ≫
            joinSpanNerveIsoSquare.hom ≫ nerveMap (squareFaceFunctor 0) =
            nerveMap (Join.inclLeft SpanPoset.{u} (Discrete PUnit.{u + 1})) ≫
              joinSpanNerveIsoSquare.hom ≫ nerveMap (squareFaceFunctor 0) := by
          rw [← Category.assoc, ← Category.assoc,
            simplicialJoinInl_naturality, Category.id_comp, nerveJoinIso_inl']
        simp only [Category.assoc] at hl1 hl2 ⊢
        rw [hl1, hl2]
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        apply ULift.ext; apply Prod.ext
        · exact (congrFun Fin.succAbove_zero (x.obj i).down.1.1).symm
        · rfl
      · intro y
        have hr1 : simplicialJoinInr (nerve SpanPoset.{u}) (Δ[0] : SSet.{u}) ≫
            simplicialJoinBifunctor.map ((nerveIsoOfOrderIso eSpanR).hom ×ₘ 𝟙 Δ[0]) ≫
            simplicialJoinBifunctor.map (iYZY'_All5 ×ₘ 𝟙 Δ[0]) ≫ all5RightConeIsoPrism.hom =
            stdZeroIsoNerveDiscretePUnit.hom ≫
            nerveMap (Join.inclRight (PrismSub.{u} pAll5) (Discrete PUnit.{u + 1})) ≫
            joinAll5NerveIsoPrism.hom := by
          rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
            ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
            all5RightConeIsoPrism_inr]
        have hr2 : simplicialJoinInr (nerve SpanPoset.{u}) (Δ[0] : SSet.{u}) ≫
            simplicialJoinBifunctor.map (𝟙 (nerve SpanPoset.{u}) ×ₘ stdZeroIsoNerveDiscretePUnit.hom) ≫
            (nerveJoinIso SpanPoset.{u} (Discrete PUnit.{u + 1})).inv ≫
            joinSpanNerveIsoSquare.hom ≫ nerveMap (squareFaceFunctor 0) =
            stdZeroIsoNerveDiscretePUnit.hom ≫
            nerveMap (Join.inclRight SpanPoset.{u} (Discrete PUnit.{u + 1})) ≫
            joinSpanNerveIsoSquare.hom ≫ nerveMap (squareFaceFunctor 0) := by
          rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
            simplicialJoinInr_naturality, Category.assoc, Category.assoc, Category.assoc,
            ← Category.assoc (simplicialJoinInr _ _), nerveJoinIso_inr']
        simp only [Category.assoc] at hr1 hr2 ⊢
        rw [hr1, hr2]
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        rfl
    rw [← hcompR, ← isColimitDiagram_iff_of_iso (nerveIsoOfOrderIso eSpanR) fYZY',
      IsColimitDiagram, IsInfinityColimit]
    exact isInfinityColimit_eq_diagram hfYZY'_inl fYZY' rfl hfYZY'_inl
  have houter_iff : IsPushoutSquare (outerSquareInclusion ≫ σ) ↔
      IsInitial (simplicialUndercategory qXZX') (φ.app (op ⦋0⦌) σtilde) := by
    rw [isPushoutSquare_iff_nerveSpan]
    let eSpanO : SpanPoset.{u} ≃o PrismSub.{u} pXZX' :=
      { toFun := fun ⟨⟨p, h⟩⟩ ↦ ⟨⟨(Fin.succAbove (1 : Fin 3) p.1, p.2), succAbove1_mem_pXZX' p h⟩⟩
        invFun := fun ⟨⟨p, h⟩⟩ ↦ ⟨⟨(if p.1 = 0 then 0 else 1, p.2), invOuter_ne11 p h⟩⟩
        left_inv := fun ⟨⟨p, _⟩⟩ ↦ by
          apply ULift.ext; apply Subtype.ext; exact invOuter_left_inv p
        right_inv := fun ⟨⟨p, h⟩⟩ ↦ by
          apply ULift.ext; apply Subtype.ext; exact invOuter_right_inv p h
        map_rel_iff' := by
          rintro ⟨⟨⟨a, b⟩, ha⟩⟩ ⟨⟨⟨c, d⟩, hc⟩⟩
          change (Fin.succAbove (1 : Fin 3) a, b) ≤ (Fin.succAbove (1 : Fin 3) c, d) ↔ (a, b) ≤ (c, d)
          fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide }
    let fXZX' : simplicialJoin (nerve (PrismSub.{u} pXZX')) (Δ[0] : SSet.{u}) ⟶ C :=
      simplicialJoinBifunctor.map (iXZX'_All5 ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        all5RightConeIsoPrism.hom ≫ τ
    have hfXZX'_inl : simplicialJoinInl (nerve (PrismSub.{u} pXZX')) (Δ[0] : SSet.{u}) ≫
        fXZX' = qXZX' := by
      dsimp only [fXZX']
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hall5_inl]
      dsimp only [iXZX'_All5, qAll5, qXZX']
      rw [← Category.assoc, nerveMap_comp']; rfl
    have hφ_val : φ.app (op ⦋0⦌) σtilde =
        (simplicialUndercategoryVertexEquiv qXZX').symm ⟨fXZX', hfXZX'_inl⟩ := by
      apply SSet.yonedaEquiv.symm.injective
      apply (simplicialUndercategoryHomEquiv qXZX' Δ[0]).injective
      apply Subtype.ext
      have hcomp : SSet.yonedaEquiv.symm (φ.app (op ⦋0⦌) σtilde) = SSet.yonedaEquiv.symm σtilde ≫ φ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hrhs : SSet.yonedaEquiv.symm ((simplicialUndercategoryVertexEquiv qXZX').symm ⟨fXZX', hfXZX'_inl⟩) =
          (simplicialUndercategoryHomEquiv qXZX' Δ[0]).symm ⟨fXZX', hfXZX'_inl⟩ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact simplicialUndercategoryVertexEquiv_symm_apply qXZX' ⟨fXZX', hfXZX'_inl⟩
      have hσt : SSet.yonedaEquiv.symm σtilde =
          (simplicialUndercategoryHomEquiv qAll5 Δ[0]).symm ⟨all5RightConeIsoPrism.hom ≫ τ, hall5_inl⟩ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact simplicialUndercategoryVertexEquiv_symm_apply qAll5 ⟨all5RightConeIsoPrism.hom ≫ τ, hall5_inl⟩
      rw [hcomp, hrhs, Equiv.apply_symm_apply, simplicialUndercategoryHomEquiv_change,
        Category.comp_id, hσt, Equiv.apply_symm_apply]
    rw [hφ_val]
    have hcompO : simplicialJoinBifunctor.map
        ((nerveIsoOfOrderIso eSpanO).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ fXZX' =
        simplicialJoinBifunctor.map (𝟙 (nerve SpanPoset.{u}) ×ₘ stdZeroIsoNerveDiscretePUnit.hom) ≫
          (nerveJoinIso SpanPoset.{u} (Discrete PUnit.{u + 1})).inv ≫
          joinSpanNerveIsoSquare.hom ≫ squareIsoNerve.inv ≫ outerSquareInclusion ≫ σ := by
      dsimp only [fXZX', outerSquareInclusion, τ]
      have hsq : squareIsoNerve.inv ≫ (stdSimplex.δ (1 : Fin 3) ⊗ₘ 𝟙 Δ[1]) =
          nerveMap (squareFaceFunctor 1) ≫ prismIsoNerve.inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, ← squareFace_prismIsoNerve 1, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      rw [← Category.assoc (squareIsoNerve.inv), hsq, Category.assoc]
      simp only [← Category.assoc]
      congr 2
      apply nerve_poset_join_hom_ext
      · intro x
        have hl1 : simplicialJoinInl (nerve SpanPoset.{u}) (Δ[0] : SSet.{u}) ≫
            simplicialJoinBifunctor.map ((nerveIsoOfOrderIso eSpanO).hom ×ₘ 𝟙 Δ[0]) ≫
            simplicialJoinBifunctor.map (iXZX'_All5 ×ₘ 𝟙 Δ[0]) ≫ all5RightConeIsoPrism.hom =
            (nerveIsoOfOrderIso eSpanO).hom ≫ iXZX'_All5 ≫ nerveMap subToPrism := by
          rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
            ← Category.assoc _ (simplicialJoinBifunctor.map (iXZX'_All5 ×ₘ 𝟙 Δ[0])),
            simplicialJoinInl_naturality, Category.assoc, all5RightConeIsoPrism_inl]
        have hl2 : simplicialJoinInl (nerve SpanPoset.{u}) (Δ[0] : SSet.{u}) ≫
            simplicialJoinBifunctor.map (𝟙 (nerve SpanPoset.{u}) ×ₘ stdZeroIsoNerveDiscretePUnit.hom) ≫
            (nerveJoinIso SpanPoset.{u} (Discrete PUnit.{u + 1})).inv ≫
            joinSpanNerveIsoSquare.hom ≫ nerveMap (squareFaceFunctor 1) =
            nerveMap (Join.inclLeft SpanPoset.{u} (Discrete PUnit.{u + 1})) ≫
              joinSpanNerveIsoSquare.hom ≫ nerveMap (squareFaceFunctor 1) := by
          rw [← Category.assoc, ← Category.assoc,
            simplicialJoinInl_naturality, Category.id_comp, nerveJoinIso_inl']
        simp only [Category.assoc] at hl1 hl2 ⊢
        rw [hl1, hl2]
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        rfl
      · intro y
        have hr1 : simplicialJoinInr (nerve SpanPoset.{u}) (Δ[0] : SSet.{u}) ≫
            simplicialJoinBifunctor.map ((nerveIsoOfOrderIso eSpanO).hom ×ₘ 𝟙 Δ[0]) ≫
            simplicialJoinBifunctor.map (iXZX'_All5 ×ₘ 𝟙 Δ[0]) ≫ all5RightConeIsoPrism.hom =
            stdZeroIsoNerveDiscretePUnit.hom ≫
            nerveMap (Join.inclRight (PrismSub.{u} pAll5) (Discrete PUnit.{u + 1})) ≫
            joinAll5NerveIsoPrism.hom := by
          rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
            ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
            all5RightConeIsoPrism_inr]
        have hr2 : simplicialJoinInr (nerve SpanPoset.{u}) (Δ[0] : SSet.{u}) ≫
            simplicialJoinBifunctor.map (𝟙 (nerve SpanPoset.{u}) ×ₘ stdZeroIsoNerveDiscretePUnit.hom) ≫
            (nerveJoinIso SpanPoset.{u} (Discrete PUnit.{u + 1})).inv ≫
            joinSpanNerveIsoSquare.hom ≫ nerveMap (squareFaceFunctor 1) =
            stdZeroIsoNerveDiscretePUnit.hom ≫
            nerveMap (Join.inclRight SpanPoset.{u} (Discrete PUnit.{u + 1})) ≫
            joinSpanNerveIsoSquare.hom ≫ nerveMap (squareFaceFunctor 1) := by
          rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
            simplicialJoinInr_naturality, Category.assoc, Category.assoc, Category.assoc,
            ← Category.assoc (simplicialJoinInr _ _), nerveJoinIso_inr']
        simp only [Category.assoc] at hr1 hr2 ⊢
        rw [hr1, hr2]
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        rfl
    rw [← hcompO, ← isColimitDiagram_iff_of_iso (nerveIsoOfOrderIso eSpanO) fXZX',
      IsColimitDiagram, IsInfinityColimit]
    exact isInfinityColimit_eq_diagram hfXZX'_inl fXZX' rfl hfXZX'_inl
  rw [hright_iff, houter_iff,
    ← isInitial_iff_of_trivialKanFibrations hψ_tf σtilde,
    ← isInitial_iff_of_trivialKanFibrations hφ_tf σtilde]

/-! ### Dual: Pullback pasting law (dual of HTT Lemma 4.4.2.1) -/

/-- Reversing both factors identifies `(Δ[1] ⊗ Δ[1])ᵒᵖ ≅ Δ[1] ⊗ Δ[1]`. -/
@[expose]
def squareOpIso : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).op ≅ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  (Functor.Monoidal.μIso opFunctor _ _).symm ≪≫
    (stdSimplex.opIso ⦋1⦌ ⊗ᵢ stdSimplex.opIso ⦋1⦌)

/-- Reversing both factors identifies `(Δ[2] ⊗ Δ[1])ᵒᵖ ≅ Δ[2] ⊗ Δ[1]`. -/
@[expose]
def prismOpIso : ((Δ[2] : SSet.{u}) ⊗ Δ[1]).op ≅ (Δ[2] : SSet.{u}) ⊗ Δ[1] :=
  (Functor.Monoidal.μIso opFunctor _ _).symm ≪≫
    (stdSimplex.opIso ⦋2⦌ ⊗ᵢ stdSimplex.opIso ⦋1⦌)

/-- The canonical order-reversing isomorphism `(Λ²₀)ᵒᵖ ≅ Λ²₂`. -/
def horn20OpIsoHorn22 : (horn 2 (0 : Fin 3) : SSet.{u}).op ≅ (horn 2 (2 : Fin 3) : SSet.{u}) :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦
        let y := SSet.opObjEquiv x
        ⟨(stdSimplex.opIso ⦋2⦌).hom.app d (SSet.opObjEquiv.symm y.1), by
          have h := SSet.op_horn.{u} (0 : Fin 3)
          change _ ∈ (horn.{u} 2 (0 : Fin 3).rev).obj d
          rw [← h]
          change (stdSimplex.opIso ⦋2⦌).inv.app d
              ((stdSimplex.opIso ⦋2⦌).hom.app d (SSet.opObjEquiv.symm y.1)) ∈
            (horn.{u} 2 (0 : Fin 3)).op.obj d
          rw [Iso.hom_inv_id_app_apply, SSet.Subcomplex.mem_op_obj_iff, Equiv.apply_symm_apply]
          exact y.2⟩
      invFun := fun z ↦
        SSet.opObjEquiv.symm ⟨SSet.opObjEquiv ((stdSimplex.opIso ⦋2⦌).inv.app d z.1), by
          have hz : z.1 ∈ ((horn.{u} 2 (0 : Fin 3)).op.preimage (stdSimplex.opIso ⦋2⦌).inv).obj d := by
            rw [SSet.op_horn.{u} (0 : Fin 3)]
            exact z.2
          exact (SSet.Subcomplex.mem_op_obj_iff _ _).1 hz⟩
      left_inv := fun x ↦ by
        apply SSet.opObjEquiv.injective; apply Subtype.ext
        simp
      right_inv := fun z ↦ by
        apply Subtype.ext
        simp })
    (fun {d₁ d₂} α ↦ by
      ext x; apply Subtype.ext
      exact ConcreteCategory.congr_hom ((stdSimplex.opIso ⦋2⦌).hom.naturality α) _)

/-- Reindexing a limit diagram along an isomorphism `K' ≅ K` preserves `IsLimitDiagram`. -/
private theorem isLimitDiagram_iff_of_iso {K K' C : SSet.{u}} (e : K' ≅ K)
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    IsLimitDiagram f ↔
      IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ f) := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f
  let g := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ f
  have hcomp : simplicialJoinInr (Δ[0] : SSet.{u}) K' ≫ g = e.hom ≫ p := by
    dsimp only [g, p]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
  let eOver : simplicialOvercategory p ≅ simplicialOvercategory (e.hom ≫ p) :=
    { hom := simplicialOvercategoryChange (r := e.hom ≫ p) p e.hom (𝟙 C) (by simp)
      inv := simplicialOvercategoryChange (r := p) (e.hom ≫ p) e.inv (𝟙 C) (by
        rw [Category.comp_id, ← Category.assoc, e.inv_hom_id, Category.id_comp])
      hom_inv_id := by
        apply Yoneda.fullyFaithful.map_injective; ext T x
        change (x ≫ _) ≫ _ = x
        apply (simplicialOvercategoryHomEquiv p T.unop).injective; apply Subtype.ext
        simp only [simplicialOvercategoryHomEquiv_change, Category.comp_id,
          ← Category.assoc, joinMap_comp, Iso.inv_hom_id, joinMap_id, Category.id_comp]
      inv_hom_id := by
        apply Yoneda.fullyFaithful.map_injective; ext T x
        change (x ≫ _) ≫ _ = x
        apply (simplicialOvercategoryHomEquiv (e.hom ≫ p) T.unop).injective; apply Subtype.ext
        simp only [simplicialOvercategoryHomEquiv_change, Category.comp_id,
          ← Category.assoc, joinMap_comp, Iso.hom_inv_id, joinMap_id, Category.id_comp] }
  have hc : eOver.hom.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) =
      (simplicialOvercategoryVertexEquiv (e.hom ≫ p)).symm ⟨g, hcomp⟩ := by
    apply (simplicialOvercategoryVertexEquiv (e.hom ≫ p)).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    have h1 : SSet.yonedaEquiv.symm
        (eOver.hom.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩)) =
        SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) ≫ eOver.hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [simplicialOvercategoryVertexEquiv_apply, h1, simplicialOvercategoryHomEquiv_change,
      Category.comp_id]
    have hf : SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) =
        (simplicialOvercategoryHomEquiv p Δ[0]).symm ⟨f, rfl⟩ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact simplicialOvercategoryVertexEquiv_symm_apply p ⟨f, rfl⟩
    rw [hf, Equiv.apply_symm_apply]
  rw [IsLimitDiagram, IsLimitDiagram, IsInfinityLimit, IsInfinityLimit]
  have hiso : IsFinal (simplicialOvercategory p) ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) ↔
      IsFinal (simplicialOvercategory (e.hom ≫ p))
        (eOver.hom.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩)) := by
    refine ⟨fun h ↦ IsFinal.map_iso h eOver, fun h ↦ ?_⟩
    have h' := IsFinal.map_iso h eOver.symm
    rwa [Iso.symm_hom, Iso.hom_inv_id_app_apply] at h'
  rw [hiso, hc]
  exact isInfinityLimit_eq_diagram hcomp.symm g hcomp rfl

/-- Under `squareOpIso`, a square `σ : Δ[1] ⊗ Δ[1] ⟶ C` is a pullback square in `C` if and only
if `squareOpIso.inv ≫ opFunctor.map σ` is a pushout square in `Cᵒᵖ`. -/
theorem isPullbackSquare_iff_isPushoutSquare_op {C : SSet.{u}}
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPullbackSquare σ ↔ IsPushoutSquare (squareOpIso.inv ≫ opFunctor.map σ) := by
  let eC : (C.op).op ≅ C := SSet.opEquivalence.counitIso.app C
  let eSq : (((Δ[1] : SSet.{u}) ⊗ Δ[1]).op).op ≅ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    SSet.opEquivalence.counitIso.app ((Δ[1] : SSet.{u}) ⊗ Δ[1])
  rw [IsPushoutSquare, isColimitDiagram_iff_isLimitDiagram_op,
    isLimitDiagram_iff_postcomp_iso _ eC,
    isLimitDiagram_iff_of_iso horn20OpIsoHorn22.symm, IsPullbackSquare]
  have hsq_nat :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn20OpIsoHorn22.inv) ≫
        (opUnderJoin0Iso (horn 2 (0 : Fin 3) : SSet.{u})).inv ≫
        opFunctor.map (horn20RightConeIsoSquare.hom ≫ squareOpIso.inv) ≫
        eSq.hom =
      horn22LeftConeIsoSquare.hom := by
    apply (cancel_mono squareIsoNerve.hom).1
    apply nerve_poset_join_hom_ext
    · intro y
      have hL : simplicialJoinInl (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn20OpIsoHorn22.inv) ≫
          (opUnderJoin0Iso (horn 2 (0 : Fin 3) : SSet.{u})).inv ≫
          opFunctor.map (horn20RightConeIsoSquare.hom ≫ squareOpIso.inv) ≫
          eSq.hom ≫ squareIsoNerve.hom =
          (stdSimplex.opIso ⦋0⦌).inv ≫
            opFunctor.map (stdZeroIsoNerveDiscretePUnit.hom ≫
              nerveMap (Join.inclRight SpanPoset.{u} (Discrete PUnit.{u + 1})) ≫
              joinSpanNerveIsoSquare.hom ≫ squareIsoNerve.inv ≫ squareOpIso.inv) ≫
            eSq.hom ≫ squareIsoNerve.hom := by
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
          ← Category.assoc, opUnderJoin0Iso_inv_inl, Category.assoc]
        congr 1
        rw [← Category.assoc (opFunctor.map (simplicialJoinInr _ _)), ← Functor.map_comp]
        congr 2
        dsimp only [horn20RightConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
        rw [Iso.prod_hom, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
          simplicialJoinInr_naturality, Category.assoc, Category.assoc, Category.assoc,
          Category.assoc, ← Category.assoc (simplicialJoinInr _ _), nerveJoinIso_inr']
      have hR : simplicialJoinInl (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ≫
          horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom =
          stdZeroIsoNerveDiscretePUnit.hom ≫
            nerveMap (Join.inclLeft (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
            joinCospanNerveIsoSquare.hom := by
        dsimp only [horn22LeftConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
        rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, ← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality,
          Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInl _ _), nerveJoinIso_inl']
      simp only [Category.assoc] at hL hR ⊢
      rw [hL, hR]
      have hy : y = stdSimplex.obj₀Equiv.symm 0 := by
        apply stdSimplex.ext; intro i
        exact Subsingleton.elim (α := Fin 1) _ _
      rw [hy]
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases i
      rfl
    · intro x
      have hL : simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn20OpIsoHorn22.inv) ≫
          (opUnderJoin0Iso (horn 2 (0 : Fin 3) : SSet.{u})).inv ≫
          opFunctor.map (horn20RightConeIsoSquare.hom ≫ squareOpIso.inv) ≫
          eSq.hom ≫ squareIsoNerve.hom =
          horn20OpIsoHorn22.inv ≫
            opFunctor.map (horn20IsoNerveSpan.hom ≫
              nerveMap (Join.inclLeft SpanPoset.{u} (Discrete PUnit.{u + 1})) ≫
              joinSpanNerveIsoSquare.hom ≫ squareIsoNerve.inv ≫ squareOpIso.inv) ≫
            eSq.hom ≫ squareIsoNerve.hom := by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
          ← Category.assoc (simplicialJoinInr _ _), opUnderJoin0Iso_inv_inr]
        congr 1
        rw [← Category.assoc (opFunctor.map (simplicialJoinInl _ _)), ← Functor.map_comp]
        congr 2
        dsimp only [horn20RightConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
        rw [Iso.prod_hom, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
          simplicialJoinInl_naturality, Category.assoc, Category.assoc, Category.assoc,
          Category.assoc, ← Category.assoc (simplicialJoinInl _ _), nerveJoinIso_inl']
      have hR : simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ≫
          horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom =
          horn22IsoNerveCospan.hom ≫
            nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
            joinCospanNerveIsoSquare.hom := by
        dsimp only [horn22LeftConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
        rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, ← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality,
          Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInr _ _), nerveJoinIso_inr']
      simp only [Category.assoc] at hL hR ⊢
      rw [hL, hR]
      have hx : ∃ k : Fin 3, stdSimplex.asOrderHom x.1 0 = k := ⟨stdSimplex.asOrderHom x.1 0, rfl⟩
      obtain ⟨k, hk⟩ := hx
      have hxe : x = ⟨stdSimplex.obj₀Equiv.symm k, by
          rw [horn_obj]; intro huniv
          have h : (if k = 0 then (1 : Fin 3) else 0) ∈ Set.range
              (stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.symm k)) ∪ {2} := by
            rw [huniv]; trivial
          rcases h with ⟨i, hi⟩ | h2
          · fin_cases i
            change k = if k = 0 then 1 else 0 at hi
            fin_cases k <;> exact absurd hi (by decide)
          · change (if k = 0 then (1 : Fin 3) else 0) = 2 at h2
            fin_cases k <;> exact absurd h2 (by decide)⟩ := by
        apply Subtype.ext; apply stdSimplex.ext; intro i
        fin_cases i; exact hk
      rw [hxe]
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases i
      fin_cases k <;> rfl
  have hcomp :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn20OpIsoHorn22.symm.hom) ≫
        ((opUnderJoin0Iso (horn 2 (0 : Fin 3) : SSet.{u})).inv ≫
          opFunctor.map (horn20RightConeIsoSquare.hom ≫ squareOpIso.inv ≫ opFunctor.map σ)) ≫
        eC.hom =
      horn22LeftConeIsoSquare.hom ≫ σ := by
    have hnat : opFunctor.map (opFunctor.map σ) ≫ eC.hom = eSq.hom ≫ σ :=
      SSet.opEquivalence.counitIso.hom.naturality σ
    calc simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn20OpIsoHorn22.symm.hom) ≫
          ((opUnderJoin0Iso (horn 2 (0 : Fin 3) : SSet.{u})).inv ≫
            opFunctor.map (horn20RightConeIsoSquare.hom ≫ squareOpIso.inv ≫ opFunctor.map σ)) ≫
          eC.hom
        = simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn20OpIsoHorn22.inv) ≫
            (opUnderJoin0Iso (horn 2 (0 : Fin 3) : SSet.{u})).inv ≫
            opFunctor.map (horn20RightConeIsoSquare.hom ≫ squareOpIso.inv) ≫
            (opFunctor.map (opFunctor.map σ) ≫ eC.hom) := by
          rw [← Category.assoc (horn20RightConeIsoSquare.hom), Functor.map_comp]
          simp only [Iso.symm_hom, Category.assoc]
      _ = (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn20OpIsoHorn22.inv) ≫
            (opUnderJoin0Iso (horn 2 (0 : Fin 3) : SSet.{u})).inv ≫
            opFunctor.map (horn20RightConeIsoSquare.hom ≫ squareOpIso.inv) ≫
            eSq.hom) ≫ σ := by
          rw [hnat]; simp only [Category.assoc]
      _ = horn22LeftConeIsoSquare.hom ≫ σ := congrArg (· ≫ σ) hsq_nat
  rw [hcomp]

/-- **Dual of HTT Lemma 4.4.2.1 (Pullback pasting law).** Let `C` be an ∞-category and
`σ : Δ[2] ⊗ Δ[1] ⟶ C` be a pasting diagram of two squares. If the right square is a pullback in
`C`, then the left square is a pullback in `C` if and only if the outer square is a pullback in
`C`. -/
theorem isPullbackSquare_left_iff_outer_of_right {C : SSet.{u}} [C.Quasicategory]
    (σ : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hright : IsPullbackSquare (rightSquareInclusion ≫ σ)) :
    IsPullbackSquare (leftSquareInclusion ≫ σ) ↔
      IsPullbackSquare (outerSquareInclusion ≫ σ) := by
  let σop : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C.op := prismOpIso.inv ≫ opFunctor.map σ
  have hface_op : ∀ (k : Fin 3),
      (stdSimplex.δ k.rev ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ prismOpIso.inv =
        squareOpIso.inv ≫ opFunctor.map (stdSimplex.δ k ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) := by
    intro k
    dsimp only [prismOpIso, squareOpIso, Iso.trans_inv, Iso.symm_inv, MonoidalCategory.tensorIso_inv,
      Functor.Monoidal.μIso_hom]
    rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
    have hδ : stdSimplex.δ k.rev ≫ (stdSimplex.opIso ⦋2⦌).inv =
        (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ k) := by
      have h := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ k.rev)
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ k.rev) = SimplexCategory.δ k := by
        ext i
        simp [SimplexCategory.rev_map_apply, SimplexCategory.δ, Fin.succAbove_rev_left, Fin.rev_rev]
      rwa [hrev] at h
    have h1 : (stdSimplex.δ k.rev ≫ (stdSimplex.opIso ⦋2⦌).inv) ⊗ₘ (stdSimplex.opIso ⦋1⦌).inv =
        ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ k)) ⊗ₘ
          ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (𝟙 (Δ[1] : SSet.{u}))) := by
      rw [hδ, opFunctor.map_id, Category.comp_id]
    rw [h1, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, Category.assoc]
    congr 1
  have hL : leftSquareInclusion ≫ σop = squareOpIso.inv ≫ opFunctor.map (rightSquareInclusion ≫ σ) := by
    dsimp only [σop, leftSquareInclusion, rightSquareInclusion]
    rw [← Category.assoc, show (2 : Fin 3) = (0 : Fin 3).rev from rfl, hface_op 0,
      Category.assoc, Functor.map_comp]
  have hR : rightSquareInclusion ≫ σop = squareOpIso.inv ≫ opFunctor.map (leftSquareInclusion ≫ σ) := by
    dsimp only [σop, leftSquareInclusion, rightSquareInclusion]
    rw [← Category.assoc, show (0 : Fin 3) = (2 : Fin 3).rev from rfl, hface_op 2,
      Category.assoc, Functor.map_comp]
  have hO : outerSquareInclusion ≫ σop = squareOpIso.inv ≫ opFunctor.map (outerSquareInclusion ≫ σ) := by
    dsimp only [σop, outerSquareInclusion]
    calc (stdSimplex.δ (1 : Fin 3) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ prismOpIso.inv ≫ opFunctor.map σ
        = ((stdSimplex.δ (1 : Fin 3).rev ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ prismOpIso.inv) ≫ opFunctor.map σ := by
          rw [Category.assoc]; rfl
      _ = squareOpIso.inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 3) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ opFunctor.map σ := by
          rw [hface_op 1, Category.assoc]
      _ = squareOpIso.inv ≫ opFunctor.map ((stdSimplex.δ (1 : Fin 3) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ σ) := by
          rw [Functor.map_comp]
  rw [isPullbackSquare_iff_isPushoutSquare_op, ← hL] at hright
  rw [isPullbackSquare_iff_isPushoutSquare_op, isPullbackSquare_iff_isPushoutSquare_op, ← hR, ← hO]
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  exact isPushoutSquare_right_iff_outer_of_left σop hright

end

end HigherToposTheory
