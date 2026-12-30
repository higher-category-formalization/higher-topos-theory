module

public import HigherToposTheory.Chapter6.CatInfinityLexFactorization
public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
public import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter2.UndercategoryFiberLimits
import all HigherToposTheory.Chapter2.UndercategoryFiberLimits
import HigherToposTheory.Chapter2.CartesianFiberSequences
import all HigherToposTheory.Chapter2.RelativeCones
import all LeanFormalizations.Quasicategories.PrefixPointJoinHorn
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Extending a supplied Cat∞ cocone along its apex functor

The simplicial undercategory supplies an interval over the specified
apex edge. Its other end gives a cocone over the same original diagram,
and the triangles in the interval compute its legs.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (prefixPointJoinStdIso prefixPointJoinStdIso_base
  prefixPointJoinStdIso_map_delta sameColor_induction splice)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.FiniteLimitColimit

noncomputable section

/-- Transport a supplied cocone along a specified apex edge in a quasicategory. -/
theorem exists_coconeInterval {J X : SSet.{u}} [X.Quasicategory]
    (c : simplicialRightCone J ⟶ X) (e : (Δ[1] : SSet.{u}) ⟶ X)
    (he : stdSimplex.δ (1 : Fin 2) ≫ e = simplicialRightConePoint.app J ≫ c) :
    ∃ t : simplicialJoin J (Δ[1] : SSet.{u}) ⟶ X,
      joinIntervalConeInclusion J 0 ≫ t = c ∧ simplicialJoinInr J Δ[1] ≫ t = e := by
  let p := simplicialRightConeDiagram.app J ≫ c
  let r := simplicialUndercategoryProjection p
  let c₀ := (simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨c, rfl⟩
  have hc₀ : c₀ ≫ r = simplicialRightConePoint.app J ≫ c := by
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    rfl
  have sq : CommSq c₀ (stdSimplex.δ (1 : Fin 2)) r e := ⟨hc₀.trans he.symm⟩
  let : sq.HasLift :=
    (isLeftAnodyne_stdSimplex_δ_one _ (isLeftFibration_simplicialUndercategoryProjection p)).sq_hasLift sq
  let z := sq.lift
  have hz : stdSimplex.δ (1 : Fin 2) ≫ z = c₀ := sq.fac_left
  let t := (simplicialUndercategoryHomEquiv p Δ[1] z).val
  refine ⟨t, ?_, ?_⟩
  · have h := simplicialUndercategoryHomEquiv_naturality p (stdSimplex.δ (1 : Fin 2)) z
    rw [hz, Equiv.apply_symm_apply] at h
    exact h.symm
  · exact (simplicialUndercategoryProjection_homEquiv p z).symm.trans sq.fac_right

/-- The edge from a vertex of the diagram to the apex of the actual joined cocone. -/
def coconeLeg {J X : SSet.{u}} (c : simplicialRightCone J ⟶ X)
    (j : (Δ[0] : SSet.{u}) ⟶ J) : (Δ[1] : SSet.{u}) ⟶ X :=
  (prefixPointJoinStdIso 0).inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c

set_option backward.isDefEq.respectTransparency false in
theorem coconeLeg_source {J X : SSet.{u}} (c : simplicialRightCone J ⟶ X)
    (j : (Δ[0] : SSet.{u}) ⟶ J) :
    stdSimplex.δ (1 : Fin 2) ≫ coconeLeg c j = j ≫ simplicialRightConeDiagram.app J ≫ c := by
  rw [coconeLeg, ← LeanFormalizations.Quasicategories.prefixPointJoinStdIso_vertex, Category.assoc,
    Iso.hom_inv_id_assoc, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem coconeLeg_target {J X : SSet.{u}} (c : simplicialRightCone J ⟶ X)
    (j : (Δ[0] : SSet.{u}) ⟶ J) :
    stdSimplex.δ (0 : Fin 2) ≫ coconeLeg c j = simplicialRightConePoint.app J ≫ c := by
  rw [coconeLeg, ← prefixPointJoinStdIso_base 0, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- At each diagram vertex the supplied interval gives an actual triangle in
the ambient quasicategory, with the two original legs and the apex edge. -/
theorem exists_coconeLegTriangle {J X : SSet.{u}}
    (t : simplicialJoin J (Δ[1] : SSet.{u}) ⟶ X)
    (j : (Δ[0] : SSet.{u}) ⟶ J) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ X,
      stdSimplex.δ (2 : Fin 3) ≫ σ = coconeLeg (joinIntervalConeInclusion J 0 ≫ t) j ∧
      stdSimplex.δ (0 : Fin 3) ≫ σ = simplicialJoinInr J Δ[1] ≫ t ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ = coconeLeg (joinIntervalConeInclusion J 1 ≫ t) j := by
  let F := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}
  let σ := (prefixPointJoinStdIso 1).inv ≫ F.map (j ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ t
  have hLeg (i : Fin 2) :
      stdSimplex.δ i.rev.succ ≫ σ = coconeLeg (joinIntervalConeInclusion J i ≫ t) j := by
    let d := stdSimplex.δ.{u} i.rev
    have h := prefixPointJoinStdIso_map_delta.{u} (n := 0) i.rev
    have h' := congrArg (fun f ↦ (prefixPointJoinStdIso 0).inv ≫ f ≫
      (prefixPointJoinStdIso 1).inv) h
    simp only [Iso.hom_inv_id, Category.assoc, Category.comp_id, Iso.inv_hom_id_assoc] at h'
    dsimp only [σ]
    rw [← Category.assoc, ← h', coconeLeg]
    simp only [Category.assoc]
    apply congrArg ((prefixPointJoinStdIso 0).inv ≫ ·)
    change F.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ d) ≫ F.map (j ×ₘ 𝟙 _) ≫ t =
      F.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ F.map (𝟙 J ×ₘ d) ≫ t
    simp only [← Category.assoc, ← F.map_comp, prod_comp, Category.id_comp, Category.comp_id]
  refine ⟨σ, hLeg 0, ?_, hLeg 1⟩
  dsimp only [σ]
  rw [← prefixPointJoinStdIso_base 1, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
  rfl

private def mixedEdge {J T : SSet.{u}} (j : (Δ[0] : SSet.{u}) ⟶ J)
    (v : (Δ[0] : SSet.{u}) ⟶ T) : (Δ[1] : SSet.{u}) ⟶ simplicialJoin J T :=
  (prefixPointJoinStdIso 0).inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (j ×ₘ v)

set_option backward.isDefEq.respectTransparency false in
private theorem joinEdge_cases {J T : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ simplicialJoin J T) :
    (∃ a : (Δ[1] : SSet.{u}) ⟶ J, e = a ≫ simplicialJoinInl J T) ∨
    (∃ a : (Δ[1] : SSet.{u}) ⟶ T, e = a ≫ simplicialJoinInr J T) ∨
    (∃ j : (Δ[0] : SSet.{u}) ⟶ J, ∃ v : (Δ[0] : SSet.{u}) ⟶ T, e = mixedEdge j v) := by
  have h := sameColor_induction
    (fun k (a _ : (Δ[k] : SSet.{u}) ⟶
        LeanFormalizations.Quasicategories.simplicialJoin J T) ↦
      ∀ h : k = 1, (∃ j : Δ[k] ⟶ J, a = j ≫ simplicialJoinInl J T) ∨
        (∃ j : Δ[k] ⟶ T, a = j ≫ simplicialJoinInr J T) ∨
        (∃ j : Δ[0] ⟶ J, ∃ v : Δ[0] ⟶ T, eqToHom (by subst k; rfl) ≫ a = mixedEdge j v))
    (fun _ x _ _ ↦ Or.inl ⟨x, rfl⟩)
    (fun _ y _ _ ↦ Or.inr (Or.inl ⟨y, rfl⟩))
    (fun k l x _ y _ h ↦ by
      have hk : k = 0 := by omega
      have hl : l = 0 := by omega
      subst k
      subst l
      refine Or.inr (Or.inr ⟨x, y, ?_⟩)
      have hp : (LeanFormalizations.Quasicategories.prefixPointOrdinalIso 0).hom = 𝟙 ⦋1⦌ := by
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext j
        apply Fin.ext
        exact LeanFormalizations.Quasicategories.prefixPointOrdinalIso_value 0 j
      have hi : (LeanFormalizations.Quasicategories.prefixPointOrdinalIso 0).inv = 𝟙 ⦋1⦌ := by
        have hh := (LeanFormalizations.Quasicategories.prefixPointOrdinalIso 0).inv_hom_id
        rw [hp] at hh
        exact (Category.comp_id _).symm.trans hh
      have he : (prefixPointJoinStdIso.{u} 0).inv =
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv := by
        change stdSimplex.map _ ≫ _ = _
        exact (congrArg (fun z ↦ z ≫ _) ((congrArg stdSimplex.map hi).trans (stdSimplex.map_id _))).trans
          (Category.id_comp _)
      simp only [eqToHom_refl, Category.id_comp, mixedEdge, splice, he]) e e rfl rfl
  rcases h with h | h | ⟨j, v, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨j, v, (Category.id_comp e).symm.trans h⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem mixedEdge_restrict {J T X : SSet.{u}}
    (q : simplicialJoin J T ⟶ X) (j : (Δ[0] : SSet.{u}) ⟶ J)
    (v : (Δ[0] : SSet.{u}) ⟶ T) :
    mixedEdge j v ≫ q = coconeLeg
      (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 J ×ₘ v) ≫ q) j := by
  unfold mixedEdge coconeLeg
  simp only [Category.assoc]
  apply congrArg ((prefixPointJoinStdIso 0).inv ≫ ·)
  rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- A parametrized cocone lands in Cat∞ˡᵉˣ if the base, the apex diagram,
and every cocone obtained at a vertex of the parameter land there. -/
theorem exists_catInfinityLexJoin {J T : SSet.{u+1}}
    (b : simplicialJoin J T ⟶ catInfinity.{u})
    (hBase : ∃ p : J ⟶ (catInfinityLex.{u} : SSet.{u+1}),
      p ≫ catInfinityLex.{u}.ι = simplicialJoinInl J T ≫ b)
    (hApex : ∃ p : T ⟶ (catInfinityLex.{u} : SSet.{u+1}),
      p ≫ catInfinityLex.{u}.ι = simplicialJoinInr J T ≫ b)
    (hCone : ∀ v : (Δ[0] : SSet.{u+1}) ⟶ T, ∃ q : simplicialRightCone J ⟶
      (catInfinityLex.{u} : SSet.{u+1}), q ≫ catInfinityLex.{u}.ι =
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 J ×ₘ v) ≫ b) :
    ∃ q : simplicialJoin J T ⟶ (catInfinityLex.{u} : SSet.{u+1}),
      q ≫ catInfinityLex.{u}.ι = b := by
  have hJ := (factorsThrough_catInfinityLex_iff _).1 hBase
  have hT := (factorsThrough_catInfinityLex_iff _).1 hApex
  apply (factorsThrough_catInfinityLex_iff b).2
  constructor
  · intro v
    rcases simplicialJoin_vertex_cases v with ⟨j, rfl⟩ | ⟨v, rfl⟩
    · exact (Category.assoc j (simplicialJoinInl J T) b).symm ▸ hJ.1 j
    · exact (Category.assoc v (simplicialJoinInr J T) b).symm ▸ hT.1 v
  · intro e
    rcases joinEdge_cases e with ⟨j, rfl⟩ | ⟨v, rfl⟩ | ⟨j, v, rfl⟩
    · rw [Category.assoc]
      exact hJ.2 j
    · rw [Category.assoc]
      exact hT.2 v
    · let c : simplicialRightCone J ⟶ catInfinity.{u} :=
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 J ×ₘ v) ≫ b
      have hm : coconeLeg (𝟙 (simplicialRightCone J)) j ≫ c = coconeLeg c j := by
        dsimp only [coconeLeg]
        rw [Category.assoc, Category.assoc]
        exact congrArg (fun f ↦ (prefixPointJoinStdIso 0).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (j ×ₘ 𝟙 (Δ[0] : SSet.{u+1})) ≫ f) (Category.id_comp c)
      rw [mixedEdge_restrict]
      exact hm ▸ ((factorsThrough_catInfinityLex_iff c).1 (hCone v)).2
        (coconeLeg (𝟙 (simplicialRightCone J)) j)


set_option backward.isDefEq.respectTransparency false in
/-- Check the actual cocone by its original base, apex, and mixed edges.
This gives an extension of the supplied diagram over the literal join. -/
theorem exists_catInfinityLexCocone {J : SSet.{u+1}}
    (p : J ⟶ (catInfinityLex.{u} : SSet.{u+1}))
    (c : simplicialRightCone J ⟶ catInfinity.{u})
    (hc : simplicialRightConeDiagram.app J ≫ c = p ≫ catInfinityLex.{u}.ι)
    (hApex : AdmitsFiniteColimits
      (catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ c))).val.op)
    (hLegs : ∀ j, PreservesFiniteLimitDiagrams (CatEdge.edgeFunctor (coconeLeg c j))) :
    ∃ q : simplicialRightCone J ⟶ (catInfinityLex.{u} : SSet.{u+1}),
      simplicialRightConeDiagram.app J ≫ q = p ∧ q ≫ catInfinityLex.{u}.ι = c := by
  have hp := (factorsThrough_catInfinityLex_iff (p ≫ catInfinityLex.{u}.ι)).1 ⟨p, rfl⟩
  have hv (v : (Δ[0] : SSet.{u+1}) ⟶ simplicialRightCone J) :
      AdmitsFiniteColimits (catInfinity.vertexEquiv (SSet.yonedaEquiv (v ≫ c))).val.op := by
    rcases simplicialJoin_vertex_cases v with ⟨j, hj⟩ | ⟨w, hw⟩
    · change v = j ≫ simplicialRightConeDiagram.app J at hj
      rw [hj, Category.assoc, hc]
      exact hp.1 j
    · have h : w = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
      change v = w ≫ simplicialRightConePoint.app J at hw
      rw [hw, h, Category.id_comp]
      exact hApex
  have he (e : (Δ[1] : SSet.{u+1}) ⟶ simplicialRightCone J) :
      PreservesFiniteLimitDiagrams (CatEdge.edgeFunctor (e ≫ c)) := by
    rcases joinEdge_cases e with ⟨j, rfl⟩ | ⟨v, rfl⟩ | ⟨j, v, rfl⟩
    · change PreservesFiniteLimitDiagrams
        (CatEdge.edgeFunctor ((j ≫ simplicialRightConeDiagram.app J) ≫ c))
      rw [Category.assoc, hc]
      exact hp.2 j
    · rw [show v = stdSimplex.isTerminalObj₀.from _ from stdSimplex.isTerminalObj₀.hom_ext _ _,
        Category.assoc]
      exact CatEdge.preservesFiniteLimitDiagrams_degenerate _
    · rw [show v = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _]
      exact hLegs j
  obtain ⟨q, hq⟩ := (factorsThrough_catInfinityLex_iff c).2 ⟨hv, he⟩
  refine ⟨q, (cancel_mono catInfinityLex.{u}.ι).1 ?_, hq⟩
  rw [Category.assoc, hq, hc]

variable {J : SSet.{u+1}}
  (p : J ⟶ (catInfinityLex.{u} : SSet.{u+1}))
  (y : (Δ[0] : SSet.{u+1}) ⟶ (catInfinityLex.{u} : SSet.{u+1}))

/-- Inclusion of the strict cocone fiber at a fixed apex into the ambient
strict cocone fiber on the underlying diagram. -/
def catInfinityLexConeFiberComparison :
    simplicialUndercategoryFiber p y ⟶
      simplicialUndercategoryFiber (p ≫ catInfinityLex.{u}.ι) (y ≫ catInfinityLex.{u}.ι) :=
  simplicialUndercategoryFiberChange p (𝟙 J) catInfinityLex.{u}.ι (Category.id_comp _) y rfl

private theorem coneFiberHomEquiv_postcomp {T : SSet.{u+1}}
    (a : T ⟶ simplicialUndercategoryFiber p y) :
    (simplicialUndercategoryFiberHomEquiv _ _ T (a ≫ catInfinityLexConeFiberComparison p y)).val =
      (simplicialUndercategoryFiberHomEquiv p y T a).val ≫ catInfinityLex.{u}.ι := by
  change (simplicialUndercategoryHomEquiv _ T ((a ≫ catInfinityLexConeFiberComparison p y) ≫
      pullback.fst (simplicialUndercategoryProjection _) _)).val = _
  rw [Category.assoc, catInfinityLexConeFiberComparison, simplicialUndercategoryFiberChange_fst,
    ← Category.assoc]
  exact simplicialUndercategoryHomEquiv_postcomp p _ _

instance : Mono (catInfinityLexConeFiberComparison p y) where
  right_cancellation {T} a b h := by
    apply (simplicialUndercategoryFiberHomEquiv p y T).injective
    apply Subtype.ext
    apply (cancel_mono catInfinityLex.{u}.ι).1
    rw [← coneFiberHomEquiv_postcomp, ← coneFiberHomEquiv_postcomp, h]

private theorem coneFiberHomEquiv_naturality {K C V T : SSet.{u}}
    (p₀ : K ⟶ C) (y₀ : (Δ[0] : SSet.{u}) ⟶ C) (v : V ⟶ T)
    (a : T ⟶ simplicialUndercategoryFiber p₀ y₀) :
    (simplicialUndercategoryFiberHomEquiv p₀ y₀ V (v ≫ a)).val =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 K ×ₘ v) ≫
        (simplicialUndercategoryFiberHomEquiv p₀ y₀ T a).val := by
  change (simplicialUndercategoryHomEquiv p₀ V ((v ≫ a) ≫ pullback.fst _ _)).val = _
  rw [Category.assoc, simplicialUndercategoryHomEquiv_naturality]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A probe of the ambient strict cocone fiber admits a lift to the actual
left exact cocone fiber if each of its vertices admits such a lift. -/
theorem exists_catInfinityLexConeFiberLift {T : SSet.{u+1}}
    (a : T ⟶ simplicialUndercategoryFiber (p ≫ catInfinityLex.{u}.ι) (y ≫ catInfinityLex.{u}.ι))
    (h : ∀ v : (Δ[0] : SSet.{u+1}) ⟶ T, ∃ z : (Δ[0] : SSet.{u+1}) ⟶
      simplicialUndercategoryFiber p y, z ≫ catInfinityLexConeFiberComparison p y = v ≫ a) :
    ∃ z : T ⟶ simplicialUndercategoryFiber p y,
      z ≫ catInfinityLexConeFiberComparison p y = a := by
  let i := catInfinityLex.{u}.ι
  let E := simplicialUndercategoryFiberHomEquiv (p ≫ i) (y ≫ i) T
  let b := E a
  obtain ⟨q, hq⟩ := exists_catInfinityLexJoin b.val
    ⟨p, b.property.1.symm⟩
    ⟨stdSimplex.isTerminalObj₀.from T ≫ y, (Category.assoc _ _ _).trans b.property.2.symm⟩
    (fun v ↦ by
      obtain ⟨z, hz⟩ := h v
      refine ⟨(simplicialUndercategoryFiberHomEquiv p y Δ[0] z).val, ?_⟩
      rw [← coneFiberHomEquiv_postcomp, hz, coneFiberHomEquiv_naturality])
  have hBase : simplicialJoinInl J T ≫ q = p := by
    apply (cancel_mono i).1
    rw [Category.assoc, hq, b.property.1]
  have hApex : simplicialJoinInr J T ≫ q = stdSimplex.isTerminalObj₀.from T ≫ y := by
    apply (cancel_mono i).1
    rw [Category.assoc, Category.assoc, hq, b.property.2]
  let z := (simplicialUndercategoryFiberHomEquiv p y T).symm ⟨q, hBase, hApex⟩
  refine ⟨z, E.injective (Subtype.ext ?_)⟩
  change (simplicialUndercategoryFiberHomEquiv _ _ T (z ≫ catInfinityLexConeFiberComparison p y)).val = _
  rw [coneFiberHomEquiv_postcomp]
  change ((simplicialUndercategoryFiberHomEquiv p y T)
    ((simplicialUndercategoryFiberHomEquiv p y T).symm ⟨q, hBase, hApex⟩)).val ≫ i = b.val
  rw [Equiv.apply_symm_apply]
  exact hq

/-- On strict cocone fibers the inclusion is exactly the full subcomplex
on the vertices of the ambient fiber which admit a left exact lift. -/
theorem range_catInfinityLexConeFiberComparison :
    Subcomplex.range (catInfinityLexConeFiberComparison p y) =
      fullVertexImage (catInfinityLexConeFiberComparison p y) := by
  let f := catInfinityLexConeFiberComparison p y
  let C := simplicialUndercategoryFiber (p ≫ catInfinityLex.{u}.ι) (y ≫ catInfinityLex.{u}.ι)
  let P : ObjectProperty C.HomotopyCategory :=
    fun w ↦ SSet.HomotopyCategory.objEquiv w ∈ Set.range (f.app (op ⦋0⦌))
  change Subcomplex.range f = fullSubcategory C P
  refine le_antisymm (range_le_fullSubcategory_of_vertices P f fun v ↦ ⟨v, rfl⟩) ?_
  intro n σ hσ
  let a := SSet.yonedaEquiv.symm σ
  have hVertex (v : (Δ[0] : SSet.{u+1}) ⟶ stdSimplex.obj n.unop) :
      ∃ z : (Δ[0] : SSet.{u+1}) ⟶ simplicialUndercategoryFiber p y, z ≫ f = v ≫ a := by
    let k := stdSimplex.fullyFaithful.preimage v
    have hk : stdSimplex.map k = v := stdSimplex.fullyFaithful.map_preimage v
    have hw := (mem_fullSubcategory_obj P σ).1 hσ k
    obtain ⟨w, hw⟩ := hw
    have hv : SSet.yonedaEquiv (v ≫ a) = C.map k.op σ := by
      rw [← hk, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    refine ⟨SSet.yonedaEquiv.symm w, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hv]
    exact hw
  obtain ⟨z, hz⟩ := exists_catInfinityLexConeFiberLift p y a hVertex
  refine ⟨SSet.yonedaEquiv z, ?_⟩
  rw [← SSet.yonedaEquiv_comp, hz, Equiv.apply_symm_apply]

end
end HigherToposTheory.FiniteLimitColimit
