module

public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import HigherToposTheory.Chapter5.PrRKappaLimits
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter6.CartesianSectionsColimitFormula
import HigherToposTheory.Chapter4.CombinatorialModelNerveLimits
import HigherToposTheory.Chapter5.AccKappaSubcategory
import HigherToposTheory.Chapter5.AccessibleFunctorsDefinition
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjointCompactObjects
import HigherToposTheory.Chapter5.AdjunctionColimitGeneration
import HigherToposTheory.Chapter5.CompactSmallColimits
import HigherToposTheory.Chapter5.KappaFilteredColimitObjects
import HigherToposTheory.Chapter5.PresentableAdjointFunctor
import HigherToposTheory.Chapter5.PresentableSectionLocalization
import HigherToposTheory.Chapter5.ProductPreservingCompactGeneration
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.PresentableFullSubcategories

/-!
# The accessibility step in the proof of HTT Proposition 5.5.7.6

[HTT §5.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=521) (April 9, 2017, printed
p. 503). The printed proof of Proposition 5.5.7.6 has one step that is not a consequence of
Theorem 5.5.3.18: the limit `C` of a small diagram of `κ`-compactly generated ∞-categories and
`κ`-continuous right adjoints is `κ`-accessible. It argues as follows. Write `C` as the
∞-category of Cartesian sections of a Cartesian fibration over the indexing simplicial set, with
fibers the `C_α`, and let `F_α ⊣ G_α` be the evaluation functors `G_α : C ⟶ C_α` with their left
adjoints. Lemma 6.3.3.7 writes `id_C` as a colimit of functors equivalent to the `F_α ∘ G_α`, so
`C` is generated under small colimits by the essential images of the `F_α`. The `C_α` are
generated under colimits by `κ`-compact objects, and the `F_α` preserve colimits and `κ`-compact
objects (Proposition 5.5.7.2). Hence `C` is generated under colimits by its `κ`-compact objects.

## Main declarations

* `HasKappaCompactRepresentatives`, `hasKappaCompactRepresentatives_of_isAccessible`: a small set
  of representatives of the `κ`-compact objects, which an accessible ∞-category in `SSet.{u + 1}`
  has (HTT Remark 5.4.2.11).
* `isKappaAccessibleQuasicategory_of_generatesUnderSmallColimits`: a presentable ∞-category
  with a small set of representatives of its `κ`-compact objects, which is generated under small
  colimits by a small set of `κ`-compact objects, is `κ`-accessible. The `κ`-filtered colimits of
  `κ`-compact objects are stable under small colimits (HTT Corollary 5.3.4.15 with
  `isStableUnderSmallColimits_kappaFilteredColimitObjects`), and they contain the generators.
  This and the following steps are stated in any ambient universe `SSet.{max (u + 1) w}`.
* `generatesUnderSmallColimits_cartesianSections`: Lemma 6.3.3.7 in the form used: the Cartesian
  sections are generated under small colimits by the values of the left adjoints `L s` of the
  evaluations on generators of the fibers.
* `isKappaAccessibleQuasicategory_cartesianSections_of_leftAdjoints`: the accessibility step, for
  given left adjoints of `κ`-continuous evaluation functors.
* `isKappaCompactlyGeneratedQuasicategory_cartesianSections`: the accessibility step with the left
  adjoints supplied by the adjoint functor theorem (HTT Corollary 5.5.2.9 (2)): the Cartesian
  sections of a Cartesian fibration over a small simplicial set, with `κ`-accessible presentable
  fibers and a presentable ∞-category of Cartesian sections whose evaluation functors are
  `κ`-continuous and preserve small limits, are `κ`-accessible.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Generation by a small set of compact objects -/

/-- A quasicategory has a small family of representatives of its `κ`-compact objects, up to
equivalence (for accessible quasicategories, HTT Remark 5.4.2.11). -/
@[expose] def HasKappaCompactRepresentatives (C : SSet.{v}) (κ : Cardinal.{u}) : Prop :=
  ∃ (P : Type u) (r : P → C _⦋0⦌), (∀ p, IsKappaCompactObject.{v, u, u} κ (r p)) ∧
    ∀ x, IsKappaCompactObject.{v, u, u} κ x →
      ∃ p, Nonempty (HomotopyCategory.mk (r p) ≅ HomotopyCategory.mk x)

/-- The `κ`-compact objects of an accessible quasicategory have a small family of
representatives up to equivalence (HTT Remark 5.4.2.11). -/
theorem hasKappaCompactRepresentatives_of_isAccessible {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsAccessibleQuasicategory.{u, u + 1} C) (κ : Cardinal.{u}) :
    HasKappaCompactRepresentatives.{u, u + 1} C κ := by
  obtain ⟨D, _, f, hf⟩ := hC.exists_smallModel_kappaCompactObjects κ
  have : (kappaCompactObjects.{u + 1, u, u} C κ).toSSet.Quasicategory :=
    fullSubcategory_quasicategory _
  have hEss := ((SimplicialMap.isGeometricEquivalence_iff f).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hf)).2
  refine ⟨D _⦋0⦌, fun d ↦ (f.app (op ⦋0⦌) (ULift.up d)).1,
    fun d ↦ (mem_kappaCompactObjects_obj_zero _).1 (f.app (op ⦋0⦌) (ULift.up d)).2, fun x hx ↦ ?_⟩
  obtain ⟨z, ⟨i⟩⟩ := hEss.mem_essImage
    (HomotopyCategory.mk ⟨x, (mem_kappaCompactObjects_obj_zero x).2 hx⟩)
  obtain ⟨d, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
  exact ⟨d.down, ⟨(mapHomotopyCategory (kappaCompactObjects.{u + 1, u, u} C κ).ι).mapIso i⟩⟩

/-- **Compact generators give accessibility.** Let `C` be a presentable quasicategory and `κ` a
regular cardinal, and suppose that the `κ`-compact objects of `C` have a small family of
representatives (`hasKappaCompactRepresentatives_of_isAccessible` provides it when `C` lies in
`SSet.{u + 1}`). If `C` is generated under small colimits by a set of `κ`-compact objects, then
`C` is `κ`-accessible: every object is the colimit of a small `κ`-filtered diagram of
`κ`-compact objects. -/
theorem isKappaAccessibleQuasicategory_of_generatesUnderSmallColimits
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) {A : Set (C _⦋0⦌)}
    (hA : ∀ a ∈ A, IsKappaCompactObject.{max (u + 1) w, u, u} κ a)
    (hgen : GeneratesUnderSmallColimits.{u} A)
    (hrep : HasKappaCompactRepresentatives.{u, max (u + 1) w} C κ) :
    IsKappaAccessibleQuasicategory.{max (u + 1) w, u, u} C κ := by
  obtain ⟨hAcc, hCol⟩ := hC
  have hFilt : HasSmallKappaFilteredColimits.{max (u + 1) w, u, u} C κ :=
    ⟨inferInstance, hκ, fun {_} _ _ d ↦ hCol d⟩
  obtain ⟨P, r, hr, hrall⟩ := hrep
  have : Small.{u} (Set.range r) := small_range r
  obtain ⟨B, _, hB, g, hg, hgess⟩ := hAcc.1.exists_isFullyFaithful_essentialImageProperty
    (Set.range r)
  -- The essential image of `g` consists of the `κ`-compact objects.
  have hess (x : C _⦋0⦌) : essentialImageProperty g (HomotopyCategory.mk x) ↔
      IsKappaCompactObject.{max (u + 1) w, u, u} κ x := by
    rw [hgess x]
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, ⟨i⟩⟩
      exact (hr p).of_iso i
    · intro hx
      obtain ⟨p, hp⟩ := hrall x hx
      exact ⟨r p, ⟨p, rfl⟩, hp⟩
  have hgc (b : B _⦋0⦌) : IsKappaCompactObject.{max (u + 1) w, u, u} κ (g.app (op ⦋0⦌) b) :=
    (hess _).1 ⟨HomotopyCategory.mk b, ⟨Iso.refl _⟩⟩
  -- The essential image is closed under `κ`-small colimits (HTT Corollary 5.3.4.15).
  have hsmall : ∀ ⦃V : SSet.{max (u + 1) w}⦄, LeanFormalizations.Quasicategories.IsKappaSmall V κ →
      ∀ c : simplicialRightCone V ⟶ C, IsColimitDiagram c →
        (∀ k : V _⦋0⦌, essentialImageProperty g (HomotopyCategory.mk
          ((simplicialRightConeDiagram.app V ≫ c).app (op ⦋0⦌) k))) →
        essentialImageProperty g (HomotopyCategory.mk (colimitConeApex c)) := by
    intro V hV c hc hk
    exact (hess _).2 (hc.isKappaCompactObject_of_vertexwise hFilt hV fun k ↦ (hess _).1 (hk k))
  have hstable : IsStableUnderSmallColimits.{u} (kappaFilteredColimitObjects.{u} g κ) :=
    @isStableUnderSmallColimits_kappaFilteredColimitObjects.{u, w, u} B C _ hB _ κ g hCol hκ hg hgc
      hsmall
  -- The generators are `κ`-filtered colimits of values of `g`.
  have hAP : ∀ a ∈ A, kappaFilteredColimitObjects.{u} g κ (HomotopyCategory.mk a) := by
    intro a ha
    obtain ⟨b, ⟨j⟩⟩ := (hess a).2 (hA a ha)
    obtain ⟨b, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective b
    exact kappaFilteredColimitObjects_of_iso j (kappaFilteredColimitObjects_apply hκ b)
  have htop := hgen _ hAP hstable
  refine ⟨hFilt, B, inferInstance, hB, g, hg, hgc, fun x ↦ ?_⟩
  have hx : x ∈ (fullSubcategory C (kappaFilteredColimitObjects.{u} g κ)).obj (op ⦋0⦌) := by
    rw [htop]
    trivial
  obtain ⟨K, hK, hKκ, d, c, h, hc, ⟨i⟩⟩ :=
    (mem_fullSubcategory_obj_zero (kappaFilteredColimitObjects.{u} g κ) x).1 hx
  exact ⟨K, hK, hKκ, d, c, h, hc, ⟨i⟩⟩

/-! ### Cartesian sections -/

section CartesianSections

variable {X S : SSet.{max (u + 1) w}} (p : X ⟶ S)

/-- **HTT Lemma 6.3.3.7, generation form.** Let `p : X ⟶ S` be a Cartesian fibration over a small
simplicial set, and let `L s` be left adjoint to the evaluation of Cartesian sections at `s`. If
every object of each fiber `X_s` is a small colimit of values of `f s`, then the Cartesian
sections of `p` are generated under small colimits by the objects `L s (f s b)`. -/
theorem generatesUnderSmallColimits_cartesianSections (hp : IsCartesianFibration p)
    [FunctorToTypes.Small.{u} S] [(cartesianSections p : SSet.{max (u + 1) w}).Quasicategory]
    (L : ∀ s : S _⦋0⦌,
      pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) w})) s) ⟶
        (cartesianSections p : SSet.{max (u + 1) w}))
    (hL : ∀ s, IsQuasicategoryLeftAdjoint (L s) (cartesianSectionsEvaluation p s))
    (B : S _⦋0⦌ → SSet.{max (u + 1) w})
    (f : ∀ s, B s ⟶ pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) w})) s))
    (hf : ∀ s (y : (pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) w})) s)) _⦋0⦌),
      ∃ (K : SSet.{max (u + 1) w}) (_ : FunctorToTypes.Small.{u} K) (d : K ⟶ B s)
        (c : simplicialRightCone K ⟶
          pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) w})) s)),
        simplicialRightConeDiagram.app K ≫ c = d ≫ f s ∧ IsColimitDiagram c ∧
          Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
            HomotopyCategory.mk y)) :
    GeneratesUnderSmallColimits.{u}
      {x | ∃ (s : S _⦋0⦌) (b : (B s) _⦋0⦌), (L s).app (op ⦋0⦌) ((f s).app (op ⦋0⦌) b) = x} := by
  intro P hPA hP
  -- The values of each `L s` lie in `P`: `L s` preserves the colimits presenting the objects of
  -- the fiber.
  have hLval (s : S _⦋0⦌)
      (y : (pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) w})) s)) _⦋0⦌) :
      P (HomotopyCategory.mk ((L s).app (op ⦋0⦌) y)) := by
    obtain ⟨K, hK, d, c, hcd, hc, ⟨i⟩⟩ := hf s y
    have hq (k : K _⦋0⦌) : P (HomotopyCategory.mk ((d ≫ f s ≫ L s).app (op ⦋0⦌) k)) :=
      hPA _ ⟨s, d.app _ k, rfl⟩
    let q : K ⟶ (fullSubcategory _ P : SSet.{max (u + 1) w}) :=
      Subcomplex.lift _ (range_le_fullSubcategory_of_vertices P _ hq)
    have hapex := hP.mem_apex q (c ≫ L s)
      (by rw [Subcomplex.lift_ι, ← Category.assoc, hcd, Category.assoc])
      ((hL s).isColimitDiagram_comp c hc)
    exact hP.mem_of_iso ((mapHomotopyCategory (L s)).mapIso i) hapex
  -- Every Cartesian section is a small colimit of objects equivalent to values of the `L s`
  -- (HTT Lemma 6.3.3.7).
  refine fullSubcategory_eq_top_of_forall fun x ↦ ?_
  obtain ⟨c, hc, hcx, hcs⟩ := exists_isColimitDiagram_vertex_cartesianSections p hp L hL x
  have hq (s : S _⦋0⦌) :
      P (HomotopyCategory.mk ((simplicialJoinInl S Δ[0] ≫ c).app (op ⦋0⦌) s)) :=
    hP.mem_of_iso (hcs s).some.symm (hLval s _)
  let q : S ⟶ (fullSubcategory _ P : SSet.{max (u + 1) w}) :=
    Subcomplex.lift _ (range_le_fullSubcategory_of_vertices P _ hq)
  have hapex := hP.mem_apex q c (Subcomplex.lift_ι _ _).symm hc
  rw [← hcx, SSet.yonedaEquiv_comp]
  exact hapex

/-- **The accessibility step of HTT Proposition 5.5.7.6, for given left adjoints.** Let
`p : X ⟶ S` be a Cartesian fibration over a small simplicial set whose ∞-category `C` of Cartesian
sections is presentable, let the fibers `X_s` be `κ`-accessible, and let the evaluations
`ev_s : C ⟶ X_s` be `κ`-continuous with left adjoints `L s`. Then `C` is `κ`-accessible. The
`L s` carry `κ`-compact objects to `κ`-compact objects (HTT Proposition 5.5.7.2 (1)), and by HTT
Lemma 6.3.3.7 their values on the `κ`-compact generators of the fibers generate `C` under small
colimits. -/
theorem isKappaAccessibleQuasicategory_cartesianSections_of_leftAdjoints
    (hp : IsCartesianFibration p) [FunctorToTypes.Small.{u} S]
    [(cartesianSections p : SSet.{max (u + 1) w}).Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w}
      (cartesianSections p : SSet.{max (u + 1) w}))
    {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hX : ∀ s : S _⦋0⦌, IsKappaAccessibleQuasicategory.{max (u + 1) w, u, u}
      (pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) w})) s)) κ)
    (L : ∀ s : S _⦋0⦌,
      pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) w})) s) ⟶
        (cartesianSections p : SSet.{max (u + 1) w}))
    (hL : ∀ s, IsQuasicategoryLeftAdjoint (L s) (cartesianSectionsEvaluation p s))
    (hev : ∀ s, IsSmallKappaContinuous.{max (u + 1) w, u, u} (cartesianSectionsEvaluation p s) κ)
    (hrep : HasKappaCompactRepresentatives.{u, max (u + 1) w}
      (cartesianSections p : SSet.{max (u + 1) w}) κ) :
    IsKappaAccessibleQuasicategory.{max (u + 1) w, u, u}
      (cartesianSections p : SSet.{max (u + 1) w}) κ := by
  choose _hFilt B _hBq _hBs f _hff hfc hgen using hX
  refine isKappaAccessibleQuasicategory_of_generatesUnderSmallColimits hC hκ
    (A := {x | ∃ (s : S _⦋0⦌) (b : (B s) _⦋0⦌), (L s).app (op ⦋0⦌) ((f s).app (op ⦋0⦌) b) = x})
    ?_ (generatesUnderSmallColimits_cartesianSections p hp L hL B f fun s y ↦ ?_) hrep
  · rintro _ ⟨s, b, rfl⟩
    obtain ⟨M, -, -⟩ := id (hL s)
    have := M.sourceQuasicategory
    exact (hL s).isKappaCompactObject_image (hev s) (hfc s b)
  · obtain ⟨K, hK, -, d, c, hcd, hc, hi⟩ := hgen s y
    exact ⟨K, hK, d, c, hcd, hc, hi⟩

/-- **The accessibility step of HTT Proposition 5.5.7.6.** Let `p : X ⟶ S` be a Cartesian
fibration over a small simplicial set whose fibers `X_s` are `κ`-compactly generated and whose
∞-category `C` of Cartesian sections is presentable. If the evaluations `ev_s : C ⟶ X_s` are
`κ`-continuous and preserve small limits, then `C` is `κ`-compactly generated. The left adjoints
of the `ev_s` exist by the adjoint functor theorem (HTT Corollary 5.5.2.9 (2)); the rest is
`isKappaAccessibleQuasicategory_cartesianSections_of_leftAdjoints`, which uses HTT Lemma 6.3.3.7
and Proposition 5.5.7.2. -/
theorem isKappaCompactlyGeneratedQuasicategory_cartesianSections
    (hp : IsCartesianFibration p) [FunctorToTypes.Small.{u} S]
    [(cartesianSections p : SSet.{max (u + 1) w}).Quasicategory]
    [∀ s : S _⦋0⦌, (pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) w})) s)).Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w}
      (cartesianSections p : SSet.{max (u + 1) w}))
    {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hX : ∀ s : S _⦋0⦌, IsKappaCompactlyGeneratedQuasicategory.{u, max (u + 1) w}
      (pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) w})) s)) κ)
    (hev : ∀ s, IsSmallKappaContinuous.{max (u + 1) w, u, u} (cartesianSectionsEvaluation p s) κ)
    (hlim : ∀ s, PreservesSmallLimits.{u} (cartesianSectionsEvaluation p s))
    (hrep : HasKappaCompactRepresentatives.{u, max (u + 1) w}
      (cartesianSections p : SSet.{max (u + 1) w}) κ) :
    IsKappaCompactlyGeneratedQuasicategory.{u, max (u + 1) w}
      (cartesianSections p : SSet.{max (u + 1) w}) κ := by
  have hL (s : S _⦋0⦌) :=
    (PresentableAdjointFunctor.exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient.{u, w}
      (cartesianSectionsEvaluation p s) hC (hX s).1).2 ⟨⟨κ, hev s⟩, hlim s⟩
  choose L hL using hL
  exact ⟨hC, isKappaAccessibleQuasicategory_cartesianSections_of_leftAdjoints p hp hC hκ
    (fun s ↦ (hX s).2) L hL hev hrep⟩

end CartesianSections

/-! ### The limit of a small diagram in `Pr^R_κ` -/

/-- **HTT Corollary 3.3.3.2 with the projections.** Let `c` be a limit diagram in
`\widehat{Cat}_∞` of a small diagram, with apex `C`. Then `C` is equivalent to the ∞-category of
Cartesian sections of a Cartesian fibration `p : X ⟶ S` over a small simplicial set, in such a way
that each evaluation `ev_s` corresponds to a projection of the limit: there are a vertex `k` of the
diagram, an edge of `c` from the apex to `k` presenting a functor `G : C ⟶ c(k)`, and an
equivalence `φ : c(k) ⟶ X_s` with `ev_s` homotopic to the composite of the equivalence of
Cartesian sections with `C`, `G` and `φ`. In the printed proofs `p` is the Cartesian fibration
classified by the diagram (on the opposite of its indexing simplicial set), and this
identification is used without comment. The base and total space are taken in the universe of
the vertices of `\widehat{Cat}_∞`, which is no restriction: the base is small and the fibers are
equivalent to vertices of `\widehat{Cat}_∞`. -/
@[expose] def LimitCartesianSectionModel : Prop :=
  ∀ {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (c : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u}), IsLimitDiagram c →
    ∀ x : (Δ[0] : SSet.{u + 2}) _⦋0⦌,
      ∃ (S X : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} S) (p : X ⟶ S),
        IsCartesianFibration p ∧
        ∃ e : (cartesianSections p : SSet.{u + 1}) ⟶
            (catInfinity.vertexEquiv ((simplicialJoinInl _ K ≫ c).app _ x)).1,
          categoricalEquivalences e ∧
          ∀ s : S _⦋0⦌, ∃ (k : K _⦋0⦌) (t : (Δ[1] : SSet.{u + 2}) ⟶ simplicialJoin Δ[0] K)
            (f : CoherentNerveEdge (C := catInfinitySimplicial.{u + 1})
              (catInfinity.vertexEquiv ((simplicialJoinInl _ K ≫ c).app _ x))
              (catInfinity.vertexEquiv ((simplicialJoinInr _ K ≫ c).app _ k))),
            f.val = t ≫ c ∧
            ∃ φ : (catInfinity.vertexEquiv ((simplicialJoinInr _ K ≫ c).app _ k)).1 ⟶
                pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) s),
              categoricalEquivalences φ ∧
              AreHomotopic (cartesianSectionsEvaluation p s)
                (e ≫ catInfinity.edgeEquiv _ _ f ≫ φ)

private theorem isKappaCompactlyGenerated_of_mem_prRKappa {κ : Cardinal.{u}}
    {x : largeCatInfinity.{u} _⦋0⦌} (hx : x ∈ (largePrRKappa.{u} κ).obj (op ⦋0⦌)) :
    IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} (catInfinity.vertexEquiv x).1 κ := by
  have h := hx.1 (𝟙 _)
  rw [op_id, CategoryTheory.Functor.map_id] at h
  exact h

/-- **The accessibility step of HTT Proposition 5.5.7.6.** Given Theorem 5.5.3.18 and Remark
5.4.7.13 in closure form and the Cartesian-section model of limits in `\widehat{Cat}_∞`
(`LimitCartesianSectionModel`), the limit in `\widehat{Cat}_∞` of a small diagram in `Pr^R_κ` is
`κ`-accessible. The limit is presentable and its projections are `κ`-continuous and preserve small
limits, so `isKappaCompactlyGeneratedQuasicategory_cartesianSections` (HTT Lemma 6.3.3.7,
Proposition 5.5.7.2 and Corollary 5.5.2.9) applies to the Cartesian sections. -/
theorem limitOfPrRKappaIsKappaAccessible {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hPrR : IsClosedUnderSmallLimitDiagrams prR.{u})
    (hFilt : IsClosedUnderSmallLimitDiagrams (largeCatKappaFiltered.{u} κ))
    (hModel : LimitCartesianSectionModel.{u}) :
    LimitOfPrRKappaIsKappaAccessible.{u} κ := by
  intro K _ c hp hc x
  obtain ⟨hcR, -⟩ := hPrR c (hp.trans (prRKappa_le_prR.{u, u + 1} κ)) hc
  obtain ⟨hcK, -⟩ := hFilt c (hp.trans (prRKappa_le_catKappaFiltered.{u, u + 1} κ)) hc
  rw [largeCatKappaFiltered, catKappaFiltered, range_le_catInfinitySubcategory_iff] at hcK
  obtain ⟨S, X, hS, p, hpC, e, he, hev⟩ := hModel c hc x
  let C := catInfinity.vertexEquiv ((simplicialJoinInl _ K ≫ c).app _ x)
  have : C.1.Quasicategory := C.2
  have : (cartesianSections p : SSet.{u + 1}).Quasicategory :=
    PresentableSectionLocalization.quasicategory_cartesianSections_of_isCartesianFibration hpC
  have : InnerFibration p := hpC.innerFibration
  have hfib (s : S _⦋0⦌) :
      (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) s)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p (SSet.const s))
  have hCpres : IsPresentableQuasicategory.{u, u + 1} C.1 :=
    (mem_prRAt_obj_zero_iff.{u, u + 1} _).1 (hcR _ ⟨(simplicialJoinInl _ K).app _ x, rfl⟩)
  have hSec : IsPresentableQuasicategory.{u, u + 1} (cartesianSections p : SSet.{u + 1}) :=
    (isPresentableQuasicategory_iff_of_categoricalEquivalences he).2 hCpres
  have hSecFilt : HasSmallKappaFilteredColimits.{u + 1, u, u}
      (cartesianSections p : SSet.{u + 1}) κ :=
    ⟨inferInstance, hκ, fun {_} _ _ d ↦ hSec.2 d⟩
  -- The evaluations and the fibers, from the projections of the limit.
  have hdata (s : S _⦋0⦌) :
      IsKappaCompactlyGeneratedQuasicategory.{u, u + 1}
          (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) s)) κ ∧
        IsSmallKappaContinuous.{u + 1, u, u} (cartesianSectionsEvaluation p s) κ ∧
        PreservesSmallLimits.{u} (cartesianSectionsEvaluation p s) := by
    obtain ⟨k, t, f, hft, φ, hφ, hhom⟩ := hev s
    let D := catInfinity.vertexEquiv ((simplicialJoinInr _ K ≫ c).app _ k)
    have : D.1.Quasicategory := D.2
    have hD : IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} D.1 κ :=
      isKappaCompactlyGenerated_of_mem_prRKappa (hp _ ⟨k, rfl⟩)
    have hmem : SSet.yonedaEquiv f.val ∈ (prRAt.{u, u + 1}).obj (op ⦋1⦌) := by
      rw [hft]
      exact hcR _ ⟨SSet.yonedaEquiv t, (SSet.yonedaEquiv_comp t c).symm⟩
    rw [← (catInfinity.edgeEquiv C D).symm_apply_apply f, mem_prRAt_edgeEquiv_symm_iff] at hmem
    have hGκ : IsSmallKappaContinuous.{u + 1, u, u} (catInfinity.edgeEquiv C D f) κ :=
      hcK.2 t C D f hft
    have hDFilt : HasSmallKappaFilteredColimits.{u + 1, u, u} D.1 κ := hD.2.1
    refine ⟨hD.of_categoricalEquivalences hφ, (IsSmallKappaContinuous.iff_of_areHomotopic hhom).2
      (AccessibleFunctorsDefinition.isSmallKappaContinuous_comp
        (IsSmallKappaContinuous.of_categoricalEquivalences hSecFilt he)
        (AccessibleFunctorsDefinition.isSmallKappaContinuous_comp hGκ
          (IsSmallKappaContinuous.of_categoricalEquivalences hDFilt hφ))),
      (preservesSmallLimits_iff_of_areHomotopic hhom).2
        (PreservesSmallLimits.comp (PreservesSmallLimits.of_categoricalEquivalences he)
          (PreservesSmallLimits.comp hmem.2.2.2
            (PreservesSmallLimits.of_categoricalEquivalences hφ)))⟩
  have hacc := (isKappaCompactlyGeneratedQuasicategory_cartesianSections.{u, 0} p hpC hSec hκ
    (fun s ↦ (hdata s).1) (fun s ↦ (hdata s).2.1) (fun s ↦ (hdata s).2.2)
    (hasKappaCompactRepresentatives_of_isAccessible hSec.1 κ)).2
  exact isKappaAccessibleQuasicategory_of_categoricalEquivalences he hacc

/-- **HTT Proposition 5.5.7.6, with the accessibility step discharged.** Let `κ` be a regular
cardinal. The ∞-category `Pr^R_κ` admits small limits, and the inclusion
`Pr^R_κ ⊆ \widehat{Cat}_∞` preserves small limits. The inputs are Theorem 5.5.3.18 and Remark
5.4.7.13 in closure form and the Cartesian-section model of limits in `\widehat{Cat}_∞`
(`LimitCartesianSectionModel`). The small limits of `\widehat{Cat}_∞` are
`largeCatInfinity_hasSmallLimits`, and the accessibility of the limit is
`limitOfPrRKappaIsKappaAccessible`. -/
theorem largePrRKappa_hasSmallLimits_and_preserves_of_cartesianSectionModel
    {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hPrR : IsClosedUnderSmallLimitDiagrams prR.{u})
    (hFilt : IsClosedUnderSmallLimitDiagrams (largeCatKappaFiltered.{u} κ))
    (hModel : LimitCartesianSectionModel.{u}) :
    (∀ {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
      (p : K ⟶ (largePrRKappa.{u} κ : SSet.{u + 2})),
      ∃ c : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (largePrRKappa.{u} κ : SSet.{u + 2}),
        simplicialJoinInr _ K ≫ c = p ∧ IsLimitDiagram c) ∧
      PreservesSmallLimitDiagrams.{u} (largePrRKappa.{u} κ).ι :=
  largePrRKappa_hasSmallLimits_and_preserves hPrR hFilt
    (limitOfPrRKappaIsKappaAccessible hκ hPrR hFilt hModel)

end

end HigherToposTheory
