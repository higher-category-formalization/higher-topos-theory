module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
public import HigherToposTheory.Chapter4.KappaSmallColimitPreservation
public import HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.FunctionSpaceVertices

/-!
# The relations for colimits of finitely complete ∞-categories

[HTT Lemma 6.3.4.4, pp. 611–612](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=629).
For a small family of functors into the ambient colimit, choose a small family
of representatives of the images of all finite limiting cones. Use their
opposites so that the relations have the orientation of HTT Lemma 6.3.4.2.
-/

@[expose] public section

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (PreservesKappaSmallColimits)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace FiniteLimitColimit

theorem _root_.HigherToposTheory.PreservesFiniteLimitDiagrams.comp {A B C : SSet.{u}}
    {f : A ⟶ B} {g : B ⟶ C}
    (hf : PreservesFiniteLimitDiagrams f) (hg : PreservesFiniteLimitDiagrams g) :
    PreservesFiniteLimitDiagrams (f ≫ g) := by
  intro K _ q hq
  exact (congrArg (IsLimitDiagram (K := K)) (Category.assoc q f g)).mp
    (hg K _ (hf K q hq))

theorem _root_.HigherToposTheory.PreservesFiniteLimitDiagrams.of_areHomotopic
    {A B : SSet.{u}} [B.Quasicategory]
    {f g : A ⟶ B} (hf : PreservesFiniteLimitDiagrams f) (h : AreHomotopic f g) :
    PreservesFiniteLimitDiagrams g :=
  fun K _ q hq ↦ (isLimitDiagram_iff_of_areHomotopic (AreHomotopic.comp_left q h)).1 (hf K q hq)

/-- The rank used for the finite relations is exactly `ℵ₀` in the working universe. -/
theorem isKappaClosed_aleph0_iff_admitsFiniteColimits (C : SSet.{u}) [C.Quasicategory] :
    IsKappaClosed C Cardinal.aleph0.{u} ↔ AdmitsFiniteColimits C := by
  rw [admitsFiniteColimits_iff_exists_isInfinityColimit]
  constructor
  · intro h K hK p
    exact h.exists_colimit ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).2 hK) p
  · intro h
    refine ⟨inferInstance, Cardinal.isRegular_aleph0, fun {K} hK p ↦ ?_⟩
    let : K.Finite := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).1 hK
    exact h K p

/-- Preservation at rank `ℵ₀` in the shared cocone model tests precisely
the original finite colimit diagrams. -/
theorem preservesKappaSmallColimits_aleph0_iff {C D : SSet.{u}} (f : C ⟶ D) :
    PreservesKappaSmallColimits f Cardinal.aleph0.{u} ↔ PreservesFiniteColimits f := by
  constructor
  · intro h K hK c hc
    exact isColimitDiagram_postcomp_of_preservesKappaSmallColimits h
      ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).2 hK) hc
  · intro h K hK p c hc
    let : K.Finite := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).1 hK
    obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      ((simplicialUndercategoryIsoShared p).hom.app (op ⦋0⦌))).2 c
    have hb := (isInfinityColimit_iff_isColimitCocone p b).2 hc
    have hi := h K _ ((isInfinityColimit_iff_isColimitDiagram p b).1 hb)
    let bImage := (simplicialUndercategoryPostcomp p f).app (op ⦋0⦌) b
    have hbImage : IsInfinityColimit (p ≫ f) bImage := by
      rwa [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp]
    have hMap := ConcreteCategory.congr_hom
      (congr_app (simplicialUndercategoryIsoShared_postcomp p f) (op ⦋0⦌)) b
    change (simplicialUndercategoryIsoShared (p ≫ f)).hom.app (op ⦋0⦌) bImage =
      (LeanFormalizations.Quasicategories.joinExtensionsPostcomp p f).app (op ⦋0⦌)
        ((simplicialUndercategoryIsoShared p).hom.app (op ⦋0⦌) b) at hMap
    exact hMap ▸ (isInfinityColimit_iff_isColimitCocone (p ≫ f) bImage).1 hbImage

theorem preservesFiniteLimitDiagrams_iff_op {C E : SSet.{u}} [C.Quasicategory] [E.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (f : C ⟶ E) :
    PreservesFiniteLimitDiagrams f ↔ PreservesFiniteColimits (opFunctor.map f) := by
  let : C.op.Quasicategory := quasicategory_op
  let : E.op.Quasicategory := quasicategory_op
  have hClosed := (isKappaClosed_aleph0_iff_admitsFiniteColimits C.op).2 hC
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams hC f).symm.trans
    ((isKappaLeftExact_iff_op f Cardinal.aleph0.{u}).trans
      (isRightExact_iff_preservesFiniteColimits hClosed _))

/-- The full simplicial subcategory spanned by functors satisfying a predicate. -/
def functorSubcategory (C E : SSet.{u}) (P : (C ⟶ E) → Prop) : ((ihom C).obj E).Subcomplex :=
  fullSubcategory _ (fun z ↦ P ((functionSpaceVertexEquiv C E).symm (HomotopyCategory.objEquiv z)))

/-- The full subcategory of functors preserving finite limit diagrams. This is not
`HigherToposTheory.leftExactFunctors`, which is spanned by the functors satisfying
`IsLeftExact`; the two conditions are compared only under hypotheses on the source. -/
abbrev finiteLimitPreservingFunctors (D E : SSet.{u}) : ((ihom D).obj E).Subcomplex :=
  functorSubcategory D E PreservesFiniteLimitDiagrams

/-- The full subcategory of functors that are left exact on each specified stage. -/
abbrev stagewiseLeftExactFunctors {I : Type u} {A : I → SSet.{u}} {C : SSet.{u}}
    (φ : ∀ i, A i ⟶ C) (E : SSet.{u}) : ((ihom C).obj E).Subcomplex :=
  functorSubcategory C E (fun G ↦ ∀ i, PreservesFiniteLimitDiagrams (φ i ≫ G))

/-- The data of a simplicial set with a specified finite set in each degree. -/
structure DegreewiseFiniteShape where
  size : SimplexCategoryᵒᵖ → ℕ
  map {n m : SimplexCategoryᵒᵖ} : (n ⟶ m) → Fin (size n) → Fin (size m)
  map_id (n) (x : Fin (size n)) : map (𝟙 n) x = x
  map_comp {n m l} (a : n ⟶ m) (b : m ⟶ l) (x : Fin (size n)) :
    map (a ≫ b) x = map b (map a x)

def DegreewiseFiniteShape.simplicialSet (S : DegreewiseFiniteShape) : SSet.{u} where
  obj n := ULift.{u} (Fin (S.size n))
  map a := ↾fun x ↦ ULift.up (S.map a x.down)
  map_id n := by ext x; exact congrArg Fin.val (S.map_id n x.down)
  map_comp a b := by ext x; exact congrArg Fin.val (S.map_comp a b x.down)

private def degreeEquiv (K : SSet.{u}) [K.Finite] (n : SimplexCategoryᵒᵖ) :
    K.obj n ≃ Fin (Nat.card (K.obj n)) :=
  Finite.equivFinOfCardEq (α := K.obj n) rfl

private def degreewiseFiniteShape (K : SSet.{u}) [K.Finite] : DegreewiseFiniteShape where
  size n := Nat.card (K.obj n)
  map {n m} a x := degreeEquiv K m (K.map a ((degreeEquiv K n).symm x))
  map_id n x := by simp
  map_comp a b x := by simp

private def degreewiseFiniteShapeIso (K : SSet.{u}) [K.Finite] :
    (degreewiseFiniteShape K).simplicialSet.{u} ≅ K :=
  NatIso.ofComponents (fun n ↦ (Equiv.ulift.trans (degreeEquiv K n).symm).toIso) (by
    intro n m a
    ext x
    change (degreeEquiv K m).symm
      (degreeEquiv K m (K.map a ((degreeEquiv K n).symm x.down))) = _
    rw [Equiv.symm_apply_apply]
    rfl)

variable {I : Type u} {A : I → SSet.{u}} {C : SSet.{u}} (φ : ∀ i, A i ⟶ C)

/-- An opposite of a finite limiting cone at a stage, with the shape presented
in a fixed small family. The proof attached to the cone concerns the very
same cone that will be sent to the ambient colimit. -/
def RelationIndex (A : I → SSet.{u}) : Type u :=
  Σ i : I, Σ S : {S : DegreewiseFiniteShape // S.simplicialSet.{u}.Finite},
    {q : simplicialRightCone S.val.simplicialSet.{u} ⟶ (A i).op // IsColimitDiagram q}

/-- The shape of the actual opposite relation. -/
def relationShape (a : RelationIndex A) : SSet.{u} :=
  a.2.1.val.simplicialSet

instance (a : RelationIndex A) : (relationShape a).Finite :=
  a.2.1.property

/-- The selected family meets the shape bound of the original colimit-relations lemma. -/
theorem relationShape_small (a : RelationIndex A) :
    HasCardinalLT (relationShape a).N Cardinal.aleph0.{u} :=
  (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff _).2 inferInstance

/-- The supplied stage cone followed by the opposite of the corresponding colimit leg. -/
def oppositeRelation (a : RelationIndex A) :
    simplicialRightCone (relationShape a) ⟶ C.op :=
  a.2.2.val ≫ opFunctor.map (φ a.1)

/-- Testing the small family tests preservation on every actual finite colimit
cone of each opposite stage. Reindexing only changes the representative of
the shape. -/
theorem sends_oppositeRelations_iff {E : SSet.{u}} {g : C.op ⟶ E} :
    (∀ a : RelationIndex A, IsColimitDiagram (oppositeRelation φ a ≫ g)) ↔
      ∀ i, PreservesFiniteColimits (opFunctor.map (φ i) ≫ g) := by
  constructor
  · intro h i K hK q hq
    let : K.Finite := hK
    let e := degreewiseFiniteShapeIso K
    let M := (degreewiseFiniteShape K).simplicialSet.{u}
    let : M.Finite := SSet.finite_of_epi e.inv
    let r : simplicialRightCone M ⟶ (A i).op :=
      simplicialRightConeFunctor.map e.hom ≫ q
    have hr : IsColimitDiagram r := (isColimitDiagram_iff_of_iso e q).1 hq
    let a : RelationIndex A := ⟨i, ⟨degreewiseFiniteShape K, inferInstance⟩, ⟨r, hr⟩⟩
    apply (isColimitDiagram_iff_of_iso e (q ≫ (opFunctor.map (φ i) ≫ g))).2
    have ha := h a
    change IsColimitDiagram ((simplicialRightConeFunctor.map e.hom ≫ q) ≫
      opFunctor.map (φ i) ≫ g) at ha
    exact (congrArg (IsColimitDiagram (K := M))
      (Category.assoc (simplicialRightConeFunctor.map e.hom) q _)).mp ha
  · intro h a
    change IsColimitDiagram ((a.2.2.val ≫ opFunctor.map (φ a.1)) ≫ g)
    exact (congrArg (IsColimitDiagram (K := relationShape a))
      (Category.assoc a.2.2.val (opFunctor.map (φ a.1)) g)).mpr
        (h a.1 (relationShape a) a.2.2.val a.2.2.property)

/-- The exact predicate on functors out of the ambient colimit. -/
theorem sends_oppositeRelations_iff_stagewiseLeftExact {E : SSet.{u}} [E.Quasicategory]
    [∀ i, (A i).Quasicategory] (hA : ∀ i, AdmitsFiniteColimits (A i).op) (G : C ⟶ E) :
    (∀ a : RelationIndex A, IsColimitDiagram (oppositeRelation φ a ≫ opFunctor.map G)) ↔
      ∀ i, PreservesFiniteLimitDiagrams (φ i ≫ G) := by
  rw [sends_oppositeRelations_iff]
  exact forall_congr' fun i ↦ by
    rw [← Functor.map_comp, preservesFiniteLimitDiagrams_iff_op (hA i)]

/-- Requiring the opposite relations cuts out precisely the full subcategory
of functors whose composites with the original legs preserve finite limits. -/
theorem relationFunctors_eq_stagewiseLeftExact {E : SSet.{u}} [E.Quasicategory]
    [∀ i, (A i).Quasicategory] (hA : ∀ i, AdmitsFiniteColimits (A i).op) :
    functorSubcategory C E (fun G ↦ ∀ a : RelationIndex A,
      IsColimitDiagram (oppositeRelation φ a ≫ opFunctor.map G)) =
      stagewiseLeftExactFunctors φ E := by
  congr 1
  funext G
  exact propext (sends_oppositeRelations_iff_stagewiseLeftExact φ hA G)

end FiniteLimitColimit
end

end HigherToposTheory
