module

public import HigherToposTheory.Chapter6.LocalicTopoi
public import HigherToposTheory.Chapter5.AdjointFunctorCategories
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.PointPairs

import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion

/-!
# Restricting adjunctions to full subcategories, compatibly with HTT Proposition 5.2.6.2

The printed proof of [HTT Lemma 6.4.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=672)
begins: "In view of Proposition 5.2.6.2, it will suffice to prove that the restriction map
`θ : M → M'` is an equivalence", where `M` and `M'` are ∞-categories of left exact left adjoints.
That is, the restriction map on right adjoints `Fun_*(Y, 𝒫(C)) ⟶ Fun_*(τ≤n-1 Y, 𝒫≤n-1(C))` is
an equivalence as soon as the restriction map on their left adjoints is.

The Book's proof of Proposition 5.2.6.2 (`exists_adjointFunctorEquivalence`) uses the simplicial
set `Paired C D` of adjunctions with coherent units. Its two endpoint projections, to the left
adjoints and to the opposite of the right adjoints, are trivial fibrations
(`TwistedAttachment.endpointFibrations`). We restrict families of adjunctions to full
subcategories. This gives a map of paired simplicial sets which lies over both restriction maps,
so the comparison is compatible with restriction, and two out of three applies.

We work with a property `Φ` of left adjoints (for instance left exactness), full subcategories
`V ⊆ C` and `W ⊆ D` preserved by the functors involved, and a property `Φ'` of the restrictions.

## Main results

- `funLeftWith Φ` and `funRightWith Φ`: the left adjoints `C ⟶ D` with property `Φ`, and the
  right adjoints whose left adjoints have property `Φ`.
- `pairedWith Φ`, `leftEndpointWith`, `rightEndpointWith`: the paired adjunctions whose left
  adjoints have property `Φ`, and its two endpoint projections. Both are trivial fibrations
  (`rlp_leftEndpointWith`, `rlp_rightEndpointWith`).
- `categoricalEquivalences_rightRestriction_of_left`: if restriction of left adjoints is an
  equivalence, then so is restriction of right adjoints.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open HigherToposTheory.AdjointFunctorCategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Homotopy invariance and uniqueness of left adjoints -/

/-- Any two left adjoints of a functor between ∞-categories are homotopic. This is
`IsQuasicategoryLeftAdjoint.areHomotopic_leftAdjoint` without its restriction on universes. -/
theorem IsQuasicategoryLeftAdjoint.areHomotopic_leftAdjoint' {C D : SSet.{w}} [C.Quasicategory]
    [D.Quasicategory] {f f' : C ⟶ D} {g : D ⟶ C} (h : IsQuasicategoryLeftAdjoint f g)
    (h' : IsQuasicategoryLeftAdjoint f' g) : AreHomotopic f f' := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : D.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have hop : AreHomotopic (opFunctor.map f) (opFunctor.map f') :=
    h.op.areHomotopic_rightAdjoint h'.op
  have h2 := ((hop.op).comp_left (opFunctorCompOpFunctorIso.inv.app C)).comp_right
    (opFunctorCompOpFunctorIso.hom.app D)
  have e (k : C ⟶ D) : (opFunctorCompOpFunctorIso.inv.app C ≫
      opFunctor.map (opFunctor.map k)) ≫ opFunctorCompOpFunctorIso.hom.app D = k := by
    rw [Category.assoc, ← Functor.comp_map, opFunctorCompOpFunctorIso.hom.naturality,
      Functor.id_map, Iso.inv_hom_id_app_assoc]
  rwa [e, e] at h2

/-- Left exactness is invariant under homotopy of functors. -/
theorem IsLeftExact.of_areHomotopic_of_admitsFiniteColimits {B X : SSet.{w}} [B.Quasicategory]
    [X.Quasicategory]
    (hB : AdmitsFiniteColimits B.op) {f g : B ⟶ X} (h : AreHomotopic f g) (hf : IsLeftExact f) :
    IsLeftExact g := by
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams hB] at hf ⊢
  exact fun K _ q hq ↦ (isLimitDiagram_iff_of_areHomotopic (h.comp_left q)).1 (hf K q hq)

/-! ### Vertices of families of functors -/

section Vertices

variable {C D K : SSet.{w}}

/-- A vertex of a simplex of a full subcategory lies in it. -/
theorem mem_fullSubcategory_vertex {X : SSet.{w}} {P : ObjectProperty X.HomotopyCategory}
    {n : SimplexCategory} {x : X.obj (op n)} (hx : x ∈ (fullSubcategory X P).obj (op n))
    (a : (Δ[0] : SSet.{w}) ⟶ stdSimplex.obj n) :
    P (HomotopyCategory.mk (SSet.yonedaEquiv (a ≫ SSet.yonedaEquiv.symm x))) := by
  rw [SSet.yonedaEquiv_comp]
  exact (mem_fullSubcategory_obj_zero P _).1
    ((fullSubcategory X P).map (stdSimplex.objEquiv (SSet.yonedaEquiv a)).op hx)

/-- The functor at a vertex of a family of left adjoints. -/
theorem leftAt_eq_vertex (l : K ⟶ (FunLeft C D : SSet)) (a : (Δ[0] : SSet.{w}) ⟶ K) :
    leftAt l a = functorSimplicialSetVertexEquiv C D
      (SSet.yonedaEquiv (a ≫ l ≫ (FunLeft C D).ι)) := by
  rw [vert_decode, uncurry_natural_left, leftAt, leftFamily, ← Category.assoc, δ₀,
    atPoint_whisker, Category.id_comp]

/-- The functor at a vertex of a family of right adjoints. -/
theorem rightAt_eq_vertex (r : K ⟶ (FunRight D C : SSet).op) (a : (Δ[0] : SSet.{w}) ⟶ K) :
    rightAt r a = functorSimplicialSetVertexEquiv D C
      (SSet.yonedaEquiv ((opPoint ≫ opFunctor.map a) ≫ (opFunctor.map r ≫
        opFunctorCompOpFunctorIso.hom.app _ ≫ (FunRight D C).ι))) := by
  rw [vert_decode, uncurry_natural_left (opPoint ≫ opFunctor.map a), rightAt, rightFamily, δ₀,
    atPoint_whisker_assoc, Category.id_comp]

end Vertices

/-! ### Lifts into opposites of subcomplexes -/

section OpLift

variable {A X Y : SSet.{w}}

/-- A map `r : A ⟶ Yᵒᵖ`, composed with `m : Y ⟶ X`, factors through the opposite of a
subcomplex `S` of `X` if the underlying map `Aᵒᵖ ⟶ X` lands in `S`. -/
@[expose] def opLift (S : X.Subcomplex) (r : A ⟶ Y.op) (m : Y ⟶ X)
    (hr : Subcomplex.range (opFunctor.map r ≫ opFunctorCompOpFunctorIso.hom.app Y ≫ m) ≤ S) :
    A ⟶ (S : SSet).op :=
  opFunctorCompOpFunctorIso.inv.app A ≫ opFunctor.map (Subcomplex.lift _ hr)

@[reassoc]
theorem opLift_ι (S : X.Subcomplex) (r : A ⟶ Y.op) (m : Y ⟶ X)
    (hr : Subcomplex.range (opFunctor.map r ≫ opFunctorCompOpFunctorIso.hom.app Y ≫ m) ≤ S) :
    opLift S r m hr ≫ opFunctor.map S.ι = r ≫ opFunctor.map m :=
  rfl

theorem opLift_comp {A' : SSet.{w}} (S : X.Subcomplex) (j : A' ⟶ A) (r : A ⟶ Y.op) (m : Y ⟶ X)
    (hr : Subcomplex.range (opFunctor.map r ≫ opFunctorCompOpFunctorIso.hom.app Y ≫ m) ≤ S)
    (hr' : Subcomplex.range (opFunctor.map (j ≫ r) ≫ opFunctorCompOpFunctorIso.hom.app Y ≫ m) ≤
      S) :
    opLift S (j ≫ r) m hr' = j ≫ opLift S r m hr :=
  rfl

end OpLift

/-! ### Left adjoints with a property, and the paired adjunctions between them -/

section Paired

variable {C D : SSet.{w}} (Φ : (C ⟶ D) → Prop)

/-- The full subcategory of `Fun(C, D)` on the left adjoints with property `Φ`. -/
@[expose] def funLeftWith : (functorSimplicialSet C D).Subcomplex :=
  fullSubcategory _ fun x ↦
    (∃ g, IsQuasicategoryLeftAdjoint
      (functorSimplicialSetVertexEquiv C D (HomotopyCategory.objEquiv x)) g) ∧
      Φ (functorSimplicialSetVertexEquiv C D (HomotopyCategory.objEquiv x))

/-- The full subcategory of `Fun(D, C)` on the right adjoints of functors with property `Φ`. -/
@[expose] def funRightWith : (functorSimplicialSet D C).Subcomplex :=
  fullSubcategory _ fun x ↦
    ∃ f, IsQuasicategoryLeftAdjoint f
      (functorSimplicialSetVertexEquiv D C (HomotopyCategory.objEquiv x)) ∧ Φ f

theorem mem_funLeftWith_iff (x : (functorSimplicialSet C D) _⦋0⦌) :
    x ∈ (funLeftWith Φ).obj (op ⦋0⦌) ↔
      (∃ g, IsQuasicategoryLeftAdjoint (functorSimplicialSetVertexEquiv C D x) g) ∧
        Φ (functorSimplicialSetVertexEquiv C D x) :=
  mem_fullSubcategory_obj_zero _ _

theorem mem_funRightWith_iff (x : (functorSimplicialSet D C) _⦋0⦌) :
    x ∈ (funRightWith Φ).obj (op ⦋0⦌) ↔
      ∃ f, IsQuasicategoryLeftAdjoint f (functorSimplicialSetVertexEquiv D C x) ∧ Φ f :=
  mem_fullSubcategory_obj_zero _ _

theorem funLeftWith_le : funLeftWith Φ ≤ FunLeft C D :=
  fun _ _ hx v ↦ (hx v).1

theorem funRightWith_le : funRightWith Φ ≤ FunRight D C := by
  intro _ _ hx v
  obtain ⟨f, hf, _⟩ := hx v
  exact ⟨f, hf⟩

/-- The paired adjunctions whose left adjoints have property `Φ` at every vertex. -/
@[expose] def pairedWith [C.Quasicategory] : (Paired C D).Subcomplex where
  obj n := {p | ∀ a : (Δ[0] : SSet.{w}) ⟶ stdSimplex.obj n.unop, Φ (leftAt p.val.left a)}
  map {n m} f p hp a := by
    change Φ (leftAt (stdSimplex.map f.unop ≫ p.val.left) a)
    rw [leftAt_comp]
    exact hp _

variable {Φ}

theorem leftAt_mem_funLeftWith {n : SimplexCategory} {l : stdSimplex.obj n ⟶ (FunLeft C D : SSet)}
    (hl : SSet.yonedaEquiv (l ≫ (FunLeft C D).ι) ∈ (funLeftWith Φ).obj (op n))
    (a : (Δ[0] : SSet.{w}) ⟶ stdSimplex.obj n) : Φ (leftAt l a) := by
  have h := mem_fullSubcategory_vertex hl a
  rw [Equiv.symm_apply_apply] at h
  rw [leftAt_eq_vertex]
  exact h.2

end Paired

/-! ### The endpoint projections of `pairedWith Φ` -/

section Endpoints

variable {C D : SSet.{w}} [C.Quasicategory] {Φ : (C ⟶ D) → Prop}

/-- Every vertex of the opposite of a standard simplex comes from a vertex of the simplex. -/
theorem exists_opPoint_vertex {n : SimplexCategory} (x : (stdSimplex.obj n).op _⦋0⦌) :
    ∃ a : (Δ[0] : SSet.{w}) ⟶ stdSimplex.obj n,
      SSet.yonedaEquiv (opPoint ≫ opFunctor.map a) = x := by
  refine ⟨SSet.yonedaEquiv.symm (SSet.opObjEquiv x), ?_⟩
  have hp : SSet.opObjEquiv (SSet.yonedaEquiv opPoint.{w}) =
      SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{w})) := by
    apply SSet.yonedaEquiv.symm.injective
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [SSet.yonedaEquiv_comp, opFunctor_map, hp, SSet.yonedaEquiv_symm_app_id]
  rfl

theorem range_left_le_funLeftWith {n : SimplexCategory} (p : (Paired C D).obj (op n))
    (hp : p ∈ (pairedWith Φ).obj (op n)) :
    Subcomplex.range (p.val.left ≫ (FunLeft C D).ι) ≤ funLeftWith Φ := by
  refine range_le_fullSubcategory_of_vertices _ _ fun x ↦ ⟨?_, ?_⟩
  · exact (mem_fullSubcategory_obj_zero _ _).1 (p.val.left.app _ x).property
  · have hx : functorSimplicialSetVertexEquiv C D ((p.val.left ≫ (FunLeft C D).ι).app _ x) =
        leftAt p.val.left (SSet.yonedaEquiv.symm x) := by
      rw [leftAt_eq_vertex, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change Φ (functorSimplicialSetVertexEquiv C D ((p.val.left ≫ (FunLeft C D).ι).app _ x))
    rw [hx]
    exact hp _

theorem range_right_le_funRightWith [D.Quasicategory] {n : SimplexCategory}
    (p : (Paired C D).obj (op n)) (hp : p ∈ (pairedWith Φ).obj (op n)) :
    Subcomplex.range (opFunctor.map p.val.right ≫ opFunctorCompOpFunctorIso.hom.app _ ≫
      (FunRight D C).ι) ≤ funRightWith Φ := by
  refine range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_
  obtain ⟨a, rfl⟩ := exists_opPoint_vertex x
  refine ⟨leftAt p.val.left a, ?_, hp a⟩
  have h := Families.adjoint_at p.property a
  rwa [rightAt_eq_vertex, SSet.yonedaEquiv_comp] at h

/-- The family of left adjoints of a simplex of `pairedWith Φ`, in `funLeftWith Φ`. -/
@[expose] def leftWith {n : SimplexCategory} (p : (Paired C D).obj (op n))
    (hp : p ∈ (pairedWith Φ).obj (op n)) : stdSimplex.obj n ⟶ (funLeftWith Φ : SSet) :=
  Subcomplex.lift _ (range_left_le_funLeftWith p hp)

theorem leftWith_homOfLE {n : SimplexCategory} (p : (Paired C D).obj (op n))
    (hp : p ∈ (pairedWith Φ).obj (op n)) :
    leftWith p hp ≫ Subcomplex.homOfLE (funLeftWith_le Φ) = p.val.left :=
  rfl

/-- The family of right adjoints of a simplex of `pairedWith Φ`, in `funRightWith Φ`. -/
@[expose] def rightWith [D.Quasicategory] {n : SimplexCategory} (p : (Paired C D).obj (op n))
    (hp : p ∈ (pairedWith Φ).obj (op n)) : stdSimplex.obj n ⟶ (funRightWith Φ : SSet).op :=
  opLift (funRightWith Φ) p.val.right (FunRight D C).ι (range_right_le_funRightWith p hp)

theorem rightWith_homOfLE [D.Quasicategory] {n : SimplexCategory} (p : (Paired C D).obj (op n))
    (hp : p ∈ (pairedWith Φ).obj (op n)) :
    rightWith p hp ≫ opFunctor.map (Subcomplex.homOfLE (funRightWith_le Φ)) = p.val.right :=
  rfl

variable (Φ) in
/-- The left endpoint projection of `pairedWith Φ`. -/
@[expose] def leftEndpointWith : (pairedWith (D := D) Φ : SSet) ⟶ (funLeftWith Φ : SSet) :=
  Subcomplex.lift ((pairedWith Φ).ι ≫ leftEndpoint C D ≫ (FunLeft C D).ι)
    (range_le_fullSubcategory_of_vertices _ _ fun p ↦
      (mem_fullSubcategory_obj_zero _ _).1 (SSet.yonedaEquiv (leftWith p.val p.property)).property)

theorem leftEndpointWith_homOfLE :
    leftEndpointWith Φ ≫ Subcomplex.homOfLE (funLeftWith_le Φ) =
      (pairedWith Φ).ι ≫ leftEndpoint C D :=
  rfl

theorem leftEndpointWith_app {n : SimplexCategory} (p : (pairedWith (D := D) Φ : SSet).obj (op n)) :
    (leftEndpointWith Φ).app _ p = SSet.yonedaEquiv (leftWith p.val p.property) :=
  rfl

variable (Φ) in
/-- The right endpoint projection of `pairedWith Φ`. -/
@[expose] def rightEndpointWith [D.Quasicategory] :
    (pairedWith (D := D) Φ : SSet) ⟶ (funRightWith Φ : SSet).op :=
  opLift (funRightWith Φ) ((pairedWith Φ).ι ≫ rightEndpoint C D) (FunRight D C).ι
    (range_le_fullSubcategory_of_vertices _ _ fun p ↦
      (mem_fullSubcategory_obj_zero _ _).1
        (SSet.yonedaEquiv (rightWith (SSet.opObjEquiv p).val (SSet.opObjEquiv p).property)).property)

theorem rightEndpointWith_homOfLE [D.Quasicategory] :
    rightEndpointWith Φ ≫ opFunctor.map (Subcomplex.homOfLE (funRightWith_le Φ)) =
      (pairedWith Φ).ι ≫ rightEndpoint C D :=
  rfl

theorem rightEndpointWith_app [D.Quasicategory] {n : SimplexCategory}
    (p : (pairedWith (D := D) Φ : SSet).obj (op n)) :
    (rightEndpointWith Φ).app _ p = SSet.yonedaEquiv (rightWith p.val p.property) :=
  rfl

end Endpoints

/-! ### Both endpoint projections are trivial fibrations -/

section Fibrations

variable {C D : SSet.{w}} [C.Quasicategory] [D.Quasicategory] {Φ : (C ⟶ D) → Prop}

/-- The left endpoint projection of `pairedWith Φ` has the right lifting property with respect
to every monomorphism. -/
theorem rlp_leftEndpointWith :
    (MorphismProperty.monomorphisms SSet.{w}).rlp (leftEndpointWith (D := D) Φ) := by
  intro A B i hi
  have hL := (TwistedAttachment.endpointFibrations (C := C) (D := D)).1 i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  have sq' : CommSq (a ≫ (pairedWith Φ).ι) i (leftEndpoint C D)
      (b ≫ Subcomplex.homOfLE (funLeftWith_le Φ)) := ⟨by
    rw [Category.assoc, ← leftEndpointWith_homOfLE, ← Category.assoc, sq.w, Category.assoc]⟩
  have hr : Subcomplex.range sq'.lift ≤ pairedWith Φ := by
    rintro ⟨n⟩ _ ⟨y, rfl⟩ a
    have h1 : (sq'.lift.app _ y).val.left =
        SSet.yonedaEquiv.symm ((b ≫ Subcomplex.homOfLE (funLeftWith_le Φ)).app _ y) := by
      rw [← leftEndpoint_app_yoneda]
      exact congrArg (fun φ ↦ SSet.yonedaEquiv.symm (φ.app _ y)) sq'.fac_right
    rw [h1]
    apply leftAt_mem_funLeftWith
    rw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
    exact (b.app _ y).property
  refine ⟨⟨⟨Subcomplex.lift _ hr, ?_, ?_⟩⟩⟩
  · apply (cancel_mono (pairedWith Φ).ι).1
    rw [Category.assoc, Subcomplex.lift_ι]
    exact sq'.fac_left
  · apply (cancel_mono (funLeftWith Φ).ι).1
    rw [← Subcomplex.homOfLE_ι (funLeftWith_le Φ), ← Category.assoc, ← Category.assoc,
      Category.assoc _ (leftEndpointWith Φ), leftEndpointWith_homOfLE, ← Category.assoc,
      Subcomplex.lift_ι, sq'.fac_right, Category.assoc]

/-- The right endpoint projection of `pairedWith Φ` has the right lifting property with respect
to every monomorphism, provided `Φ` is invariant under homotopy. -/
theorem rlp_rightEndpointWith (hΦ : ∀ f f' : C ⟶ D, AreHomotopic f f' → Φ f → Φ f') :
    (MorphismProperty.monomorphisms SSet.{w}).rlp (rightEndpointWith (D := D) Φ) := by
  intro A B i hi
  have hR := (TwistedAttachment.endpointFibrations (C := C) (D := D)).2 i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  have sq' : CommSq (a ≫ (pairedWith Φ).ι) i (rightEndpoint C D)
      (b ≫ opFunctor.map (Subcomplex.homOfLE (funRightWith_le Φ))) := ⟨by
    rw [Category.assoc, ← rightEndpointWith_homOfLE, ← Category.assoc, sq.w, Category.assoc]⟩
  have hr : Subcomplex.range sq'.lift ≤ pairedWith Φ := by
    rintro ⟨n⟩ _ ⟨y, rfl⟩ a
    have hadj := Families.adjoint_at (sq'.lift.app _ y).property a
    have h1 : (sq'.lift.app _ y).val.right =
        SSet.yonedaEquiv.symm (b.app _ y) ≫
          opFunctor.map (Subcomplex.homOfLE (funRightWith_le Φ)) := by
      rw [← rightEndpoint_app_yoneda, SSet.yonedaEquiv_symm_comp]
      exact congrArg (fun φ ↦ SSet.yonedaEquiv.symm (φ.app _ y)) sq'.fac_right
    have hR' : ∃ f, IsQuasicategoryLeftAdjoint f (rightAt (sq'.lift.app _ y).val.right a) ∧
        Φ f := by
      rw [h1, rightAt_eq_vertex, SSet.yonedaEquiv_comp]
      exact (mem_fullSubcategory_obj_zero _ _).1
        (((opFunctor.map (SSet.yonedaEquiv.symm (b.app _ y)) ≫
          opFunctorCompOpFunctorIso.hom.app _).app _
            (SSet.yonedaEquiv (opPoint ≫ opFunctor.map a))).property)
    obtain ⟨f', hf', hΦf'⟩ := hR'
    exact hΦ _ _ (hadj.areHomotopic_leftAdjoint' hf').symm hΦf'
  refine ⟨⟨⟨Subcomplex.lift _ hr, ?_, ?_⟩⟩⟩
  · apply (cancel_mono (pairedWith Φ).ι).1
    rw [Category.assoc, Subcomplex.lift_ι]
    exact sq'.fac_left
  · let : opFunctor.IsEquivalence := opEquivalence.isEquivalence_functor
    apply (cancel_mono (opFunctor.map (Subcomplex.homOfLE (funRightWith_le Φ)))).1
    rw [Category.assoc, rightEndpointWith_homOfLE, ← Category.assoc, Subcomplex.lift_ι,
      sq'.fac_right]

end Fibrations

/-! ### Restriction of functors to full subcategories -/

section Restriction

variable {C D : SSet.{w}} (V : ObjectProperty C.HomotopyCategory)
  (W : ObjectProperty D.HomotopyCategory)

theorem functionSpaceVertexEquiv_functorSimplicialSetVertexEquiv {K X : SSet.{w}}
    (x : (functorSimplicialSet K X) _⦋0⦌) :
    functionSpaceVertexEquiv K X (functorSimplicialSetVertexEquiv K X x) = x := by
  rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, Equiv.symm_apply_apply]

theorem fullRestriction_aux (S : (functorSimplicialSet C D).Subcomplex)
    (hS : ∀ x : (S : SSet) _⦋0⦌, ∀ c : C _⦋0⦌, V (HomotopyCategory.mk c) →
      W (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv C D x.val).app _ c))) :
    ∃ h' : (S : SSet) ⟶ (ihom (fullSubcategory C V : SSet)).obj (fullSubcategory D W : SSet),
      h' ≫ (ihom _).map (fullSubcategory D W).ι =
        S.ι ≫ (pre (fullSubcategory C V).ι).app D := by
  refine exists_lift_ihom_fullSubcategory _ _ fun x a ↦ ?_
  change W (HomotopyCategory.mk (((functionSpaceVertexEquiv _ D).symm
    (((pre (fullSubcategory C V).ι).app D).app (op ⦋0⦌) x.val)).app (op ⦋0⦌) a))
  rw [← functionSpaceVertexEquiv_functorSimplicialSetVertexEquiv x.val,
    functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
  exact hS x a.val ((mem_fullSubcategory_obj_zero _ _).1 a.property)

/-- Restriction of a family of functors `C ⟶ D` which preserve the full subcategories `V` and `W`
to a family of functors `V ⟶ W`. -/
@[expose] def fullRestriction (S : (functorSimplicialSet C D).Subcomplex)
    (hS : ∀ x : (S : SSet) _⦋0⦌, ∀ c : C _⦋0⦌, V (HomotopyCategory.mk c) →
      W (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv C D x.val).app _ c))) :
    (S : SSet) ⟶ functorSimplicialSet (fullSubcategory C V : SSet) (fullSubcategory D W : SSet) :=
  (fullRestriction_aux V W S hS).choose

theorem fullRestriction_spec (S : (functorSimplicialSet C D).Subcomplex)
    (hS : ∀ x : (S : SSet) _⦋0⦌, ∀ c : C _⦋0⦌, V (HomotopyCategory.mk c) →
      W (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv C D x.val).app _ c))) :
    fullRestriction V W S hS ≫ (ihom _).map (fullSubcategory D W).ι =
      S.ι ≫ (pre (fullSubcategory C V).ι).app D :=
  (fullRestriction_aux V W S hS).choose_spec

/-- On vertices, `fullRestriction` is restriction. -/
theorem fullRestriction_vertex (S : (functorSimplicialSet C D).Subcomplex)
    (hS : ∀ x : (S : SSet) _⦋0⦌, ∀ c : C _⦋0⦌, V (HomotopyCategory.mk c) →
      W (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv C D x.val).app _ c)))
    (x : (S : SSet) _⦋0⦌) :
    functorSimplicialSetVertexEquiv _ _ ((fullRestriction V W S hS).app _ x) ≫
        (fullSubcategory D W).ι =
      (fullSubcategory C V).ι ≫ functorSimplicialSetVertexEquiv C D x.val := by
  apply (functionSpaceVertexEquiv _ _).injective
  rw [← functionSpaceVertexEquiv_post, ← functionSpaceVertexEquiv_pre,
    functionSpaceVertexEquiv_functorSimplicialSetVertexEquiv,
    functionSpaceVertexEquiv_functorSimplicialSetVertexEquiv]
  exact congrArg (fun φ ↦ φ.app (op ⦋0⦌) x) (fullRestriction_spec V W S hS)

/-- The restriction `V ⟶ W` of a functor preserving full subcategories. -/
@[expose] def restrictFull (f : C ⟶ D)
    (hf : ∀ c : C _⦋0⦌, V (HomotopyCategory.mk c) → W (HomotopyCategory.mk (f.app _ c))) :
    (fullSubcategory C V : SSet) ⟶ (fullSubcategory D W : SSet) :=
  Subcomplex.lift ((fullSubcategory C V).ι ≫ f)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦
      hf x.val ((mem_fullSubcategory_obj_zero _ _).1 x.property))

@[reassoc (attr := simp)]
theorem restrictFull_ι (f : C ⟶ D)
    (hf : ∀ c : C _⦋0⦌, V (HomotopyCategory.mk c) → W (HomotopyCategory.mk (f.app _ c))) :
    restrictFull V W f hf ≫ (fullSubcategory D W).ι = (fullSubcategory C V).ι ≫ f :=
  rfl

end Restriction

/-! ### Restricted units -/

private theorem intervalEdge_whiskerRight_ι' {A C : SSet.{w}} (i : A ⟶ C) (x : A _⦋0⦌) :
    IntervalCorrespondence.intervalEdge x ≫ i ▷ (Δ[1] : SSet.{w}) =
      IntervalCorrespondence.intervalEdge (i.app (op ⦋0⦌) x) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
  · simp [IntervalCorrespondence.intervalEdge]

/-- **Restriction of a unit to full subcategories.** If `η` is a unit for `f ⊣ g`, and `θ` is a
unit transformation for the restrictions `f' ⊣ g'` of `f` and `g` to full subcategories which
restricts `η`, then `θ` is a unit. -/
theorem AdjunctionUnitTransformation.isUnit_restrict {C D : SSet.{w}} [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C} {η : AdjunctionUnitTransformation f g}
    (hη : η.IsUnit) {V : ObjectProperty C.HomotopyCategory}
    {W : ObjectProperty D.HomotopyCategory} [(fullSubcategory C V : SSet).Quasicategory]
    [(fullSubcategory D W : SSet).Quasicategory]
    {f' : (fullSubcategory C V : SSet) ⟶ (fullSubcategory D W : SSet)}
    {g' : (fullSubcategory D W : SSet) ⟶ (fullSubcategory C V : SSet)}
    (hf : f' ≫ (fullSubcategory D W).ι = (fullSubcategory C V).ι ≫ f)
    (hg : g' ≫ (fullSubcategory C V).ι = (fullSubcategory D W).ι ≫ g)
    (θ : AdjunctionUnitTransformation f' g')
    (hθ : θ.h ≫ (fullSubcategory C V).ι = (fullSubcategory C V).ι ▷ Δ[1] ≫ η.h) :
    θ.IsUnit := by
  let i := (fullSubcategory C V).ι
  let j := (fullSubcategory D W).ι
  have hf' : Subcomplex.range (i ≫ f) ≤ fullSubcategory D W := by
    rw [← hf]
    exact range_le_fullSubcategory_of_vertices _ _ fun x ↦
      (mem_fullSubcategory_obj_zero _ _).1 (f'.app (op ⦋0⦌) x).property
  have hg' : Subcomplex.range (j ≫ g) ≤ fullSubcategory C V := by
    rw [← hg]
    exact range_le_fullSubcategory_of_vertices _ _ fun x ↦
      (mem_fullSubcategory_obj_zero _ _).1 (g'.app (op ⦋0⦌) x).property
  obtain rfl : f' = Subcomplex.lift (i ≫ f) hf' :=
    (cancel_mono j).1 (hf.trans (Subcomplex.lift_ι _ _).symm)
  obtain rfl : g' = Subcomplex.lift (j ≫ g) hg' :=
    (cancel_mono i).1 (hg.trans (Subcomplex.lift_ι _ _).symm)
  let f' := Subcomplex.lift (i ≫ f) hf'
  let g' := Subcomplex.lift (j ≫ g) hg'
  refine θ.isUnit_iff_isIso_geometricHomMap.2 fun x y ↦ ?_
  have h := η.isUnit_iff_isIso_geometricHomMap.1 hη (i.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
  have hcomp : (θ.component x).map i = η.component (i.app (op ⦋0⦌) x) := by
    apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, AdjunctionUnitTransformation.component_yoneda]
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hθ)).trans ?_
    exact (congrArg (· ≫ η.h) (intervalEdge_whiskerRight_ι' i x)).trans
      (η.component_yoneda (i.app (op ⦋0⦌) x)).symm
  have hi := isIso_hMap_of_fullyFaithful i (isFullyFaithful_fullSubcategory_ι _) x
    (g'.app (op ⦋0⦌) y)
  have hj := isIso_hMap_of_fullyFaithful j (isFullyFaithful_fullSubcategory_ι _)
    (f'.app (op ⦋0⦌) x) y
  have key : θ.geometricHomMap x y ≫
      homotopyHomMap i (x := x) (y := g'.app (op ⦋0⦌) y) rfl rfl =
        homotopyHomMap j (x := f'.app (op ⦋0⦌) x) (y := y) rfl rfl ≫
          η.geometricHomMap (i.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y) := by
    rw [AdjunctionUnitTransformation.geometricHomMap,
      AdjunctionUnitTransformation.geometricHomMap, Category.assoc]
    refine (congrArg (_ ≫ ·) (preHom_map i (θ.component x) (g'.app (op ⦋0⦌) y))).trans ?_
    rw [hcomp]
    have h₁ := homotopyHomMap_comp g' i (j ≫ g) hg
      (x := f'.app (op ⦋0⦌) x) (y := y) rfl rfl rfl rfl rfl rfl
    have h₂ := homotopyHomMap_comp j g (j ≫ g) rfl
      (x := f'.app (op ⦋0⦌) x) (y := y) rfl rfl rfl rfl rfl rfl
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h₁.trans h₂.symm)).trans
      (Category.assoc _ _ _))
  refine (isIso_comp_right_iff _ (homotopyHomMap i (x := x) (y := g'.app (op ⦋0⦌) y) rfl rfl)).1 ?_
  rw [key]
  exact (isIso_comp_left_iff _ _).2 h

/-! ### Restricting paired adjunctions to full subcategories -/

section PairedRestriction

variable {C D : SSet.{w}} [C.Quasicategory] [D.Quasicategory]
  {V : ObjectProperty C.HomotopyCategory} {W : ObjectProperty D.HomotopyCategory}

variable (V W) in
/-- The data needed to restrict adjunctions `f ⊣ g` with `Φ f` to adjunctions between the full
subcategories `V ⊆ C` and `W ⊆ D` with property `Φ'`: `f` carries `V` into `W`, `g` carries `W`
into `V`, and the restriction of `f` has property `Φ'`. -/
structure RestrictionData (Φ : (C ⟶ D) → Prop)
    (Φ' : ((fullSubcategory C V : SSet) ⟶ (fullSubcategory D W : SSet)) → Prop) : Prop where
  left : ∀ f : C ⟶ D, Φ f → ∀ c : C _⦋0⦌, V (HomotopyCategory.mk c) →
    W (HomotopyCategory.mk (f.app _ c))
  right : ∀ (f : C ⟶ D) (g : D ⟶ C), IsQuasicategoryLeftAdjoint f g → Φ f →
    ∀ d : D _⦋0⦌, W (HomotopyCategory.mk d) → V (HomotopyCategory.mk (g.app _ d))
  restrict : ∀ (f : C ⟶ D) (g : D ⟶ C), IsQuasicategoryLeftAdjoint f g → Φ f →
    ∀ f' : (fullSubcategory C V : SSet) ⟶ (fullSubcategory D W : SSet),
      f' ≫ (fullSubcategory D W).ι = (fullSubcategory C V).ι ≫ f → Φ' f'

variable {Φ : (C ⟶ D) → Prop}
  {Φ' : ((fullSubcategory C V : SSet) ⟶ (fullSubcategory D W : SSet)) → Prop}
  (H : RestrictionData V W Φ Φ')

/-- Restriction of left adjoints with property `Φ` to left adjoints with property `Φ'`. -/
@[expose] def resLeft : (funLeftWith Φ : SSet) ⟶ (funLeftWith Φ' : SSet) :=
  Subcomplex.lift (fullRestriction V W (funLeftWith Φ)
      fun x c hc ↦ H.left _ ((mem_funLeftWith_iff Φ _).1 x.property).2 c hc)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      obtain ⟨⟨g, hadj⟩, hΦ⟩ := (mem_funLeftWith_iff Φ _).1 x.property
      have hv := fullRestriction_vertex V W (funLeftWith Φ)
        (fun x c hc ↦ H.left _ ((mem_funLeftWith_iff Φ _).1 x.property).2 c hc) x
      exact ⟨⟨restrictFull W V g (H.right _ g hadj hΦ),
        hadj.restrict_fullSubcategories hv (restrictFull_ι _ _ _ _)⟩,
        H.restrict _ g hadj hΦ _ hv⟩)

/-- Restriction of right adjoints of functors with property `Φ` to right adjoints of functors
with property `Φ'`. -/
@[expose] def resRight : (funRightWith Φ : SSet) ⟶ (funRightWith Φ' : SSet) :=
  Subcomplex.lift (fullRestriction W V (funRightWith Φ)
      fun x d hd ↦ by
        obtain ⟨f, hadj, hΦ⟩ := (mem_funRightWith_iff Φ _).1 x.property
        exact H.right f _ hadj hΦ d hd)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      obtain ⟨f, hadj, hΦ⟩ := (mem_funRightWith_iff Φ _).1 x.property
      have hv := fullRestriction_vertex W V (funRightWith Φ)
        (fun x d hd ↦ by
          obtain ⟨f, hadj, hΦ⟩ := (mem_funRightWith_iff Φ _).1 x.property
          exact H.right f _ hadj hΦ d hd) x
      exact ⟨restrictFull V W f (H.left f hΦ),
        hadj.restrict_fullSubcategories (restrictFull_ι _ _ _ _) hv,
        H.restrict f _ hadj hΦ _ (restrictFull_ι _ _ _ _)⟩)

/-- The restriction of the family of left adjoints of a simplex of `pairedWith Φ`. -/
@[expose] def resLeftFamily {n : SimplexCategory} (p : (Paired C D).obj (op n))
    (hp : p ∈ (pairedWith Φ).obj (op n)) :
    stdSimplex.obj n ⟶
      (FunLeft (fullSubcategory C V : SSet) (fullSubcategory D W : SSet) : SSet) :=
  leftWith p hp ≫ resLeft H ≫ Subcomplex.homOfLE (funLeftWith_le Φ')

/-- The restriction of the family of right adjoints of a simplex of `pairedWith Φ`. -/
@[expose] def resRightFamily {n : SimplexCategory} (p : (Paired C D).obj (op n))
    (hp : p ∈ (pairedWith Φ).obj (op n)) :
    stdSimplex.obj n ⟶
      (FunRight (fullSubcategory D W : SSet) (fullSubcategory C V : SSet) : SSet).op :=
  rightWith p hp ≫ opFunctor.map (resRight H ≫ Subcomplex.homOfLE (funRightWith_le Φ'))

theorem leftFamily_resLeftFamily {n : SimplexCategory} (p : (Paired C D).obj (op n))
    (hp : p ∈ (pairedWith Φ).obj (op n)) :
    leftFamily (resLeftFamily H p hp) ≫ (fullSubcategory D W).ι =
      ((fullSubcategory C V).ι ▷ stdSimplex.obj n) ≫ leftFamily p.val.left := by
  have e : resLeftFamily H p hp ≫ (FunLeft _ _).ι =
      leftWith p hp ≫ fullRestriction V W (funLeftWith Φ)
        (fun x c hc ↦ H.left _ ((mem_funLeftWith_iff Φ _).1 x.property).2 c hc) :=
    rfl
  rw [leftFamily, leftFamily, e, ← uncurry_natural_right, Category.assoc, fullRestriction_spec,
    ← Category.assoc, uncurry_pre_app]
  rfl

theorem rightFamily_resRightFamily {n : SimplexCategory} (p : (Paired C D).obj (op n))
    (hp : p ∈ (pairedWith Φ).obj (op n)) :
    rightFamily (resRightFamily H p hp) ≫ (fullSubcategory C V).ι =
      ((fullSubcategory D W).ι ▷ (stdSimplex.obj n).op) ≫ rightFamily p.val.right := by
  have e : opFunctor.map (resRightFamily H p hp) ≫ opFunctorCompOpFunctorIso.hom.app _ ≫
      (FunRight _ _).ι =
      Subcomplex.lift _ (range_right_le_funRightWith p hp) ≫ fullRestriction W V (funRightWith Φ)
        (fun x d hd ↦ by
          obtain ⟨f, hadj, hΦ⟩ := (mem_funRightWith_iff Φ _).1 x.property
          exact H.right f _ hadj hΦ d hd) :=
    rfl
  rw [rightFamily, rightFamily, e, ← uncurry_natural_right, Category.assoc, fullRestriction_spec,
    ← Category.assoc, uncurry_pre_app]
  rfl

theorem composite_resFamily {n : SimplexCategory} (p : (Paired C D).obj (op n))
    (hp : p ∈ (pairedWith Φ).obj (op n)) :
    composite (resLeftFamily H p hp) (resRightFamily H p hp) ≫ (fullSubcategory C V).ι =
      ((fullSubcategory C V).ι ▷ T (stdSimplex.obj n)) ≫ composite p.val.left p.val.right := by
  rw [composite, composite, Category.assoc, rightFamily_resRightFamily,
    CartesianMonoidalCategory.lift_whiskerRight_assoc, Category.assoc,
    leftFamily_resLeftFamily, CartesianMonoidalCategory.comp_lift_assoc,
    ← MonoidalCategory.whisker_exchange_assoc, CartesianMonoidalCategory.whiskerRight_snd_assoc]

/-- The unit family of a simplex of `pairedWith Φ`, restricted to `V`, as a map to `C`. -/
@[expose] def resUnitAux {n : SimplexCategory} (p : (Paired C D).obj (op n)) :
    ((fullSubcategory C V : SSet) ⊗ T (stdSimplex.obj n)) ⊗ (Δ[1] : SSet.{w}) ⟶ C :=
  (((fullSubcategory C V).ι ▷ T (stdSimplex.obj n)) ▷ (Δ[1] : SSet.{w})) ≫ p.val.unitFamily.h

omit [D.Quasicategory] in
private theorem resUnitAux₀ {n : SimplexCategory} (p : (Paired C D).obj (op n)) :
    SSet.ι₀ ≫ resUnitAux (V := V) p = fst _ _ ≫ (fullSubcategory C V).ι := by
  have h : SSet.ι₀ ≫ resUnitAux (V := V) p =
      ((fullSubcategory C V).ι ▷ T (stdSimplex.obj n)) ≫ SSet.ι₀ ≫ p.val.unitFamily.h := by
    rw [resUnitAux, ← Category.assoc]
    exact (congrArg (· ≫ _) (intervalFace_whiskerRight _ 0)).trans (Category.assoc _ _ _)
  rw [h, p.val.unitFamily.h₀, CartesianMonoidalCategory.whiskerRight_fst]

private theorem resUnitAux₁ {n : SimplexCategory} (p : (Paired C D).obj (op n))
    (hp : p ∈ (pairedWith Φ).obj (op n)) :
    SSet.ι₁ ≫ resUnitAux (V := V) p =
      composite (resLeftFamily H p hp) (resRightFamily H p hp) ≫ (fullSubcategory C V).ι := by
  have h : SSet.ι₁ ≫ resUnitAux (V := V) p =
      ((fullSubcategory C V).ι ▷ T (stdSimplex.obj n)) ≫ SSet.ι₁ ≫ p.val.unitFamily.h := by
    rw [resUnitAux, ← Category.assoc]
    exact (congrArg (· ≫ _) (intervalFace_whiskerRight _ 1)).trans (Category.assoc _ _ _)
  rw [h, p.val.unitFamily.h₁, composite_resFamily]

include H in
theorem range_resUnitAux {n : SimplexCategory} (p : (Paired C D).obj (op n))
    (hp : p ∈ (pairedWith Φ).obj (op n)) :
    Subcomplex.range (resUnitAux (V := V) p) ≤ fullSubcategory C V := by
  apply range_le_fullSubcategory_of_vertices
  rintro ⟨z, k⟩
  obtain ⟨t, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective k
  fin_cases t
  · have hz := congrArg (fun h ↦ h.app (op ⦋0⦌) z) (resUnitAux₀ (V := V) p)
    change (resUnitAux (V := V) p).app (op ⦋0⦌) (z, SSet.stdSimplex.obj₀Equiv.symm 0) = _ at hz
    exact hz.symm ▸ (mem_fullSubcategory_obj_zero _ _).1 ((fst (fullSubcategory C V : SSet) (T (stdSimplex.obj n))).app (op ⦋0⦌) z).property
  · have hz := congrArg (fun h ↦ h.app (op ⦋0⦌) z) (resUnitAux₁ H p hp)
    change (resUnitAux (V := V) p).app (op ⦋0⦌) (z, SSet.stdSimplex.obj₀Equiv.symm 1) = _ at hz
    exact hz.symm ▸ (mem_fullSubcategory_obj_zero _ _).1
      ((composite (resLeftFamily H p hp) (resRightFamily H p hp)).app (op ⦋0⦌) z).property

/-- The restriction of a simplex of `pairedWith Φ` to the full subcategories, as a family of
adjunctions between `V` and `W`. -/
@[expose] def resFamilies {n : SimplexCategory} (p : (Paired C D).obj (op n))
    (hp : p ∈ (pairedWith Φ).obj (op n)) :
    Families (fullSubcategory C V : SSet) (fullSubcategory D W : SSet) (stdSimplex.obj n) where
  left := resLeftFamily H p hp
  right := resRightFamily H p hp
  unitFamily :=
    { h := Subcomplex.lift _ (range_resUnitAux H p hp)
      h₀ := (cancel_mono (fullSubcategory C V).ι).1 (by
        rw [Category.assoc, Subcomplex.lift_ι]
        exact resUnitAux₀ p)
      h₁ := (cancel_mono (fullSubcategory C V).ι).1 (by
        rw [Category.assoc, Subcomplex.lift_ι]
        exact resUnitAux₁ H p hp)
      rel := by
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨_, h⟩, _⟩
        exact False.elim h }

theorem resFamilies_unitFamily_h {n : SimplexCategory} (p : (Paired C D).obj (op n))
    (hp : p ∈ (pairedWith Φ).obj (op n)) :
    (resFamilies H p hp).unitFamily.h ≫ (fullSubcategory C V).ι =
      (((fullSubcategory C V).ι ▷ T (stdSimplex.obj n)) ▷ (Δ[1] : SSet.{w})) ≫
        p.val.unitFamily.h :=
  rfl

omit [C.Quasicategory] [D.Quasicategory] in
theorem atPoint_whiskerRight_ι {X Y P : SSet.{w}} (i : X ⟶ Y) (a : (Δ[0] : SSet.{w}) ⟶ P) :
    atPoint X a ≫ (i ▷ P) = i ≫ atPoint Y a := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [atPoint]
  · simp only [atPoint, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
      CartesianMonoidalCategory.lift_snd]
    rw [← Category.assoc]
    exact congrArg (· ≫ a) (stdSimplex.isTerminalObj₀.hom_ext _ _)

theorem leftAt_resLeftFamily {n : SimplexCategory} (p : (Paired C D).obj (op n))
    (hp : p ∈ (pairedWith Φ).obj (op n)) (a : (Δ[0] : SSet.{w}) ⟶ stdSimplex.obj n) :
    leftAt (resLeftFamily H p hp) a ≫ (fullSubcategory D W).ι =
      (fullSubcategory C V).ι ≫ leftAt p.val.left a := by
  rw [leftAt, Category.assoc, leftFamily_resLeftFamily, ← Category.assoc, atPoint_whiskerRight_ι,
    Category.assoc]
  rfl

theorem rightAt_resRightFamily {n : SimplexCategory} (p : (Paired C D).obj (op n))
    (hp : p ∈ (pairedWith Φ).obj (op n)) (a : (Δ[0] : SSet.{w}) ⟶ stdSimplex.obj n) :
    rightAt (resRightFamily H p hp) a ≫ (fullSubcategory C V).ι =
      (fullSubcategory D W).ι ≫ rightAt p.val.right a := by
  rw [rightAt, Category.assoc, rightFamily_resRightFamily, ← Category.assoc,
    atPoint_whiskerRight_ι, Category.assoc]
  rfl

theorem resFamilies_unit_h {n : SimplexCategory} (p : (Paired C D).obj (op n))
    (hp : p ∈ (pairedWith Φ).obj (op n)) (a : (Δ[0] : SSet.{w}) ⟶ stdSimplex.obj n) :
    ((resFamilies H p hp).unit a).h ≫ (fullSubcategory C V).ι =
      ((fullSubcategory C V).ι ▷ (Δ[1] : SSet.{w})) ≫ (p.val.unit a).h := by
  change ((atPoint _ (twistedPoint ≫ Tmap a)) ▷ (Δ[1] : SSet.{w})) ≫
      (resFamilies H p hp).unitFamily.h ≫ (fullSubcategory C V).ι =
    ((fullSubcategory C V).ι ▷ (Δ[1] : SSet.{w})) ≫
      ((atPoint C (twistedPoint ≫ Tmap a)) ▷ (Δ[1] : SSet.{w})) ≫ p.val.unitFamily.h
  rw [resFamilies_unitFamily_h, ← MonoidalCategory.comp_whiskerRight_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, atPoint_whiskerRight_ι]

theorem resFamilies_isPointwiseUnit {n : SimplexCategory} (p : (Paired C D).obj (op n))
    (hp : p ∈ (pairedWith Φ).obj (op n)) : (resFamilies H p hp).IsPointwiseUnit := by
  intro a
  obtain ⟨η, hηh, hη⟩ := p.property a
  refine ⟨(resFamilies H p hp).unit a, rfl, ?_⟩
  exact AdjunctionUnitTransformation.isUnit_restrict hη (leftAt_resLeftFamily H p hp a)
    (rightAt_resRightFamily H p hp a) _ (by rw [resFamilies_unit_h, hηh])

theorem resFamilies_mem {n : SimplexCategory} (p : (Paired C D).obj (op n))
    (hp : p ∈ (pairedWith Φ).obj (op n)) (a : (Δ[0] : SSet.{w}) ⟶ stdSimplex.obj n) :
    Φ' (leftAt (resFamilies H p hp).left a) :=
  H.restrict _ _ (Families.adjoint_at p.property a) (hp a) _ (leftAt_resLeftFamily H p hp a)

/-- **Restriction of paired adjunctions to full subcategories**, as a map
`pairedWith Φ ⟶ pairedWith Φ'`. -/
@[expose] def pairedRestriction : (pairedWith Φ : SSet) ⟶ (pairedWith Φ' : SSet) where
  app n := ↾fun p ↦ ⟨⟨resFamilies (n := n.unop) H p.val p.property,
    resFamilies_isPointwiseUnit H p.val p.property⟩, resFamilies_mem H p.val p.property⟩
  naturality {n m} f := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    apply Subtype.ext
    apply Families.ext_of_maps
    · rfl
    · rfl
    · apply (cancel_mono (fullSubcategory C V).ι).1
      change (((fullSubcategory C V).ι ▷ _) ▷ (Δ[1] : SSet.{w})) ≫
          ((C ◁ Tmap (stdSimplex.map f.unop)) ▷ (Δ[1] : SSet.{w})) ≫
            p.val.val.unitFamily.h =
        (((fullSubcategory C V : SSet) ◁ Tmap (stdSimplex.map f.unop)) ▷ (Δ[1] : SSet.{w})) ≫
          (((fullSubcategory C V).ι ▷ _) ▷ (Δ[1] : SSet.{w})) ≫ p.val.val.unitFamily.h
      rw [← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
        MonoidalCategory.whisker_exchange]

theorem pairedRestriction_leftEndpointWith :
    pairedRestriction H ≫ leftEndpointWith Φ' = leftEndpointWith Φ ≫ resLeft H :=
  rfl

theorem pairedRestriction_rightEndpointWith :
    pairedRestriction H ≫ rightEndpointWith Φ' =
      rightEndpointWith Φ ≫ opFunctor.map (resRight H) :=
  rfl

/-- **Restriction of right adjoints is an equivalence if restriction of left adjoints is.** This
is the step "In view of Proposition 5.2.6.2, it will suffice to prove that the restriction map
`θ : M → M'` is an equivalence" of the printed proof of HTT Lemma 6.4.5.5, for any homotopy
invariant properties `Φ` and `Φ'` and full subcategories preserved by the functors involved. -/
theorem categoricalEquivalences_resRight_of_resLeft
    (hΦ : ∀ f f' : C ⟶ D, AreHomotopic f f' → Φ f → Φ f')
    (hΦ' : ∀ f f' : (fullSubcategory C V : SSet) ⟶ (fullSubcategory D W : SSet),
      AreHomotopic f f' → Φ' f → Φ' f')
    (hL : categoricalEquivalences (resLeft H)) : categoricalEquivalences (resRight H) := by
  have hLE := categoricalEquivalence_of_rlp_monomorphisms (rlp_leftEndpointWith (Φ := Φ))
  have hLE' := categoricalEquivalence_of_rlp_monomorphisms (rlp_leftEndpointWith (Φ := Φ'))
  have hRE := categoricalEquivalence_of_rlp_monomorphisms (rlp_rightEndpointWith hΦ)
  have hRE' := categoricalEquivalence_of_rlp_monomorphisms (rlp_rightEndpointWith hΦ')
  have hρ : categoricalEquivalences (pairedRestriction H) := by
    refine categoricalEquivalences.of_postcomp _ (leftEndpointWith Φ') hLE' ?_
    rw [pairedRestriction_leftEndpointWith]
    exact categoricalEquivalences.comp_mem _ _ hLE hL
  have h2 : categoricalEquivalences (rightEndpointWith Φ ≫ opFunctor.map (resRight H)) := by
    rw [← pairedRestriction_rightEndpointWith]
    exact categoricalEquivalences.comp_mem _ _ hρ hRE'
  exact (categoricalEquivalences_op_iff _).1 (categoricalEquivalences.of_precomp _ _ hRE h2)

end PairedRestriction

/-! ### Truncated objects -/

section Truncation

variable {P Y : SSet.{w}} [P.Quasicategory] [Y.Quasicategory]

/-- Left exact left adjoints `P ⟶ Y` restrict to left exact left adjoints
`τ≤k P ⟶ τ≤k Y`, and their right adjoints restrict as well. -/
theorem truncationRestrictionData (hP : AdmitsFiniteColimits P.op)
    (hY : AdmitsFiniteColimits Y.op) (k : ℤ) :
    RestrictionData (truncatedObjectProperty k P) (truncatedObjectProperty k Y)
      (fun f : P ⟶ Y ↦ IsLeftExact f)
      (fun f : (truncatedObjects k P : SSet) ⟶ (truncatedObjects k Y : SSet) ↦ IsLeftExact f) where
  left f hf c hc := hf.isTruncatedObject_map
    (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hP K p) k hc
  right f g hadj hf d hd := IsGeometricPushforward.isTruncatedObject_map ⟨f, hadj, hf⟩ hY k d hd
  restrict f g hadj hf f' hf' := by
    have hfk (x : P _⦋0⦌) (hx : IsTruncatedObject k x) :
        IsTruncatedObject k (f.app (op ⦋0⦌) x) := hf.isTruncatedObject_map
      (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hP K p) k hx
    obtain rfl : f' = truncatedObjectsMap f k hfk :=
      (cancel_mono (truncatedObjects k Y).ι).1 (hf'.trans (truncatedObjectsMap_ι _ _ _).symm)
    exact hf.restrict_truncatedObjects hP k hfk

/-- **The map `θ : M ⟶ M'` of the printed proof of HTT Lemma 6.4.5.5**: restriction of left exact
left adjoints `P ⟶ Y` to left exact left adjoints `τ≤k P ⟶ τ≤k Y`. -/
@[expose] def leftExactRestriction (hP : AdmitsFiniteColimits P.op)
    (hY : AdmitsFiniteColimits Y.op) (k : ℤ) :
    (funLeftWith (fun f : P ⟶ Y ↦ IsLeftExact f) : SSet) ⟶
      (funLeftWith (fun f : (truncatedObjects k P : SSet) ⟶ (truncatedObjects k Y : SSet) ↦
        IsLeftExact f) : SSet) :=
  resLeft (truncationRestrictionData hP hY k)

omit [P.Quasicategory] [Y.Quasicategory] in
theorem functorSimplicialSetVertexEquiv_eq_symm {K X : SSet.{w}}
    (x : (functorSimplicialSet K X) _⦋0⦌) :
    functorSimplicialSetVertexEquiv K X x = (functionSpaceVertexEquiv K X).symm x := by
  rw [Equiv.eq_symm_apply, functionSpaceVertexEquiv_functorSimplicialSetVertexEquiv]

omit [P.Quasicategory] [Y.Quasicategory] in
/-- `Fun_*(Y, P)` is the full subcategory of right adjoints of left exact functors. -/
theorem geometricMorphisms_eq_funRightWith (P Y : SSet.{w}) :
    geometricMorphisms Y P = funRightWith (fun f : P ⟶ Y ↦ IsLeftExact f) := by
  unfold ClosedComplementSubtopos.geometricMorphisms ClosedComplementSubtopos.IsGeometricMorphism
    funRightWith
  simp_rw [functorOfVertex_eq_functionSpaceVertexEquiv_symm]
  congr 1

private theorem categoricalEquivalences_homOfLE_of_eq {X : SSet.{w}} {S S' : X.Subcomplex}
    (h : S = S') : categoricalEquivalences (Subcomplex.homOfLE h.le) := by
  have : IsIso (Subcomplex.homOfLE h.le) := ⟨⟨Subcomplex.homOfLE h.ge, rfl, rfl⟩⟩
  exact categoricalEquivalences.of_isIso _

/-- **Lemma 6.4.5.5 reduces to left adjoints.** If restriction of left exact left adjoints
`θ : M ⟶ M'` is an equivalence, then so is restriction of geometric morphisms
`Fun_*(Y, P) ⟶ Fun_*(τ≤k Y, τ≤k P)`. -/
theorem categoricalEquivalences_truncationRestriction_of_leftExactRestriction
    (hP : AdmitsFiniteColimits P.op) (hY : AdmitsFiniteColimits Y.op) (k : ℤ)
    (h : categoricalEquivalences (leftExactRestriction hP hY k)) :
    categoricalEquivalences (truncationRestriction hY hP k) := by
  have hR := categoricalEquivalences_resRight_of_resLeft (truncationRestrictionData hP hY k)
    (fun f f' hff' hf ↦ hf.of_areHomotopic_of_admitsFiniteColimits hP hff')
    (fun f f' hff' hf ↦ hf.of_areHomotopic_of_admitsFiniteColimits
      (admitsFiniteColimits_op_truncatedObjects hP k) hff') h
  have e₁ := geometricMorphisms_eq_funRightWith P Y
  have e₂ := geometricMorphisms_eq_funRightWith (truncatedObjects k P : SSet)
    (truncatedObjects k Y : SSet)
  have he : truncationRestriction hY hP k = Subcomplex.homOfLE e₁.le ≫
      resRight (truncationRestrictionData hP hY k) ≫ Subcomplex.homOfLE e₂.ge := by
    apply (cancel_mono ((geometricMorphisms _ _).ι ≫
      (ihom (truncatedObjects k Y : SSet)).map (truncatedObjects k P).ι)).1
    rw [truncationRestriction_ι_map]
    change _ = Subcomplex.homOfLE e₁.le ≫ fullRestriction _ _ _ _ ≫ _
    rw [fullRestriction_spec]
    rfl
  rw [he]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_homOfLE_of_eq e₁)
    (categoricalEquivalences.comp_mem _ _ hR (categoricalEquivalences_homOfLE_of_eq e₂.symm))

end Truncation

/-! ### HTT Lemma 6.4.5.5 in terms of left adjoints -/

set_option linter.checkUnivs false in
/-- **The left adjoint form of HTT Lemma 6.4.5.5**, the statement the printed proof reduces to
"in view of Proposition 5.2.6.2". Let `C` be a small `n`-category which admits finite limits and
let `Y` be an ∞-topos. Then restriction of left exact left adjoints
`θ : M ⟶ M'`, from `𝒫(C) ⟶ Y` to `𝒫≤n-1(C) ⟶ τ≤n-1 Y`, is an equivalence of ∞-categories.
The printed `M` and `M'` consist of left exact colimit-preserving functors; between presentable
∞-categories these are the left exact left adjoints. -/
@[expose] def LocalicLeftRestrictionEquivalence (n : ℕ) : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory], IsNCategory n C → AdmitsFiniteColimits C.op →
    ∀ (Y : SSet.{max (u + 1) v}) (hY : IsInfinityTopos.{u, v} Y),
      letI : Y.Quasicategory := hY.quasicategory
      categoricalEquivalences (leftExactRestriction
        (PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, v} C) hY.admitsFiniteColimits_op
        ((n : ℤ) - 1))

/-- **HTT Lemma 6.4.5.5 follows from its left adjoint form**, by the compatibility of the
comparison of HTT Proposition 5.2.6.2 with restriction to truncated objects. -/
theorem localicRestrictionEquivalence_of_left {n : ℕ}
    (h : LocalicLeftRestrictionEquivalence.{u, v} n) : LocalicRestrictionEquivalence.{u, v} n := by
  intro C _ hC hCl Y hY
  let : Y.Quasicategory := hY.quasicategory
  exact categoricalEquivalences_truncationRestriction_of_leftExactRestriction _ _ _
    (h C hC hCl Y hY)

end

end HigherToposTheory
