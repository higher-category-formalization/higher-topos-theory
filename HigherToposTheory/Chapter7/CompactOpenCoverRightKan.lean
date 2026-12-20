module
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter6.GroupoidObjects
public import Mathlib.Topology.Sets.Compacts
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import HigherToposTheory.Chapter4.PointwiseKanExtensionTransitivity
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
# Right Kan extension along a compact-open cover

[HTT Lemma 7.3.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=795), printed pp. 777–778.

The binary hypothesis uses the presheaf restriction maps drawn at the end of
Lurie's proof. The union is the source and the intersection is the target.

The proof identifies each incoming comma in the unreversed nerve with the
poset of subordinate opens below its apex. A pointwise form of HTT 4.3.2.8
combines the binary squares after extracting a finite subcover of that apex.
-/

public section

open CategoryTheory Limits Opposite SSet TopologicalSpace
open scoped CategoryTheory.Prod MonoidalCategory Simplicial

namespace HigherToposTheory.CompactOpenCover

noncomputable section

universe u

section Poset

variable {L : Type u} [PartialOrder L]

/-- The object property of the nerve corresponding to a predicate on the underlying poset. -/
def nerveProperty (P : L → Prop) : ObjectProperty (nerve L).HomotopyCategory :=
  fun x ↦ P (nerveEquiv (SSet.HomotopyCategory.objEquiv x))

@[simp]
theorem nerveProperty_mk (P : L → Prop) (x : L) :
    nerveProperty P (SSet.HomotopyCategory.mk (nerveVertex x)) ↔ P x :=
  Iff.rfl

private abbrev subtypeInclusionFunctor {P : L → Prop} : Subtype P ⥤ L :=
  (show Monotone (Subtype.val : Subtype P → L) from fun _ _ h ↦ h).functor

private def subposetInclusion (P : L → Prop) :
    nerve (Subtype P) ⟶ (fullSubcategory (nerve L) (nerveProperty P) : SSet.{u}) :=
  SSet.Subcomplex.lift (nerveMap (subtypeInclusionFunctor (P := P))) (by
    apply range_le_fullSubcategory_of_vertices
    intro v
    obtain ⟨v, rfl⟩ := nerveVertex_surjective v
    exact (nerveProperty_mk P v.val).2 v.property)

@[reassoc (attr := simp)]
private theorem subposetInclusion_ι (P : L → Prop) :
    subposetInclusion P ≫ (fullSubcategory (nerve L) (nerveProperty P)).ι =
      nerveMap (subtypeInclusionFunctor (P := P)) :=
  SSet.Subcomplex.lift_ι _ _

/-- The original comma poset at `x` consists of all subordinate elements below `x`. -/
abbrev Below (P : L → Prop) (x : L) := { y : L // P y ∧ y ≤ x }

private def intoSubposet (P : L → Prop) (x : L) : Below P x ⥤ Subtype P :=
  { obj := fun y ↦ ⟨y.val, y.property.1⟩
    map := fun h ↦ homOfLE (leOfHom h) }

private theorem posetNerveEval_comp {K : SSet.{u}} {A B : Type u}
    [PartialOrder A] [PartialOrder B] (f : K ⟶ nerve A) (g : A ⥤ B) (v : K _⦋0⦌) :
    posetNerveEval (f ≫ nerveMap g) v = g.obj (posetNerveEval f v) :=
  rfl

private theorem evalPoint (x : L) (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    posetNerveEval (SSet.yonedaEquiv.symm (nerveVertex x)) v = x := by
  have hv : v = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  rw [hv, posetNerveEval, ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  rfl

private def boundCone {K : SSet.{u}} (f : K ⟶ nerve L) (x : L)
    (h : ∀ v : K _⦋0⦌, posetNerveEval f v ≤ x) :
    simplicialJoin K (Δ[0] : SSet.{u}) ⟶ nerve L :=
  (nervePosetJoinHomEquiv K Δ[0] L).symm
    ⟨⟨f, SSet.yonedaEquiv.symm (nerveVertex x)⟩, fun v w ↦ (h v).trans_eq (evalPoint x w).symm⟩

@[reassoc (attr := simp)]
private theorem boundCone_inl {K : SSet.{u}} (f : K ⟶ nerve L) (x : L) (h) :
    simplicialJoinInl K Δ[0] ≫ boundCone f x h = f :=
  nervePosetJoinHomEquiv_symm_inl _

@[reassoc (attr := simp)]
private theorem boundCone_inr {K : SSet.{u}} (f : K ⟶ nerve L) (x : L) (h) :
    simplicialJoinInr K Δ[0] ≫ boundCone f x h = SSet.yonedaEquiv.symm (nerveVertex x) :=
  nervePosetJoinHomEquiv_symm_inr _

private def belowCone (P : L → Prop) (x : L) :
    simplicialJoin (nerve (Below P x)) (Δ[0] : SSet.{u}) ⟶ nerve L :=
  boundCone (nerveMap (subtypeInclusionFunctor (P := fun y ↦ P y ∧ y ≤ x))) x (fun v ↦ by
    obtain ⟨v, rfl⟩ := nerveVertex_surjective v
    exact v.property.2)

private abbrev comma (P : L → Prop) (x : L) :=
  PointwiseKanExtension.commaLink (nerveProperty P) (nerveVertex x)

private abbrev evaluateComma (P : L → Prop) (x : L) :
    simplicialJoin (comma P x) (Δ[0] : SSet.{u}) ⟶ nerve L :=
  PointwiseKanExtension.linkEvaluation (fullSubcategory (nerve L) (nerveProperty P)).ι
    (SSet.yonedaEquiv.symm (nerveVertex x))

private def toComma (P : L → Prop) (x : L) : nerve (Below P x) ⟶ comma P x :=
  pullback.lift
    ((simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm (nerveVertex x)) _).symm
      ⟨belowCone P x, by simp [belowCone]⟩)
    (nerveMap (intoSubposet P x) ≫ subposetInclusion P) (by
      rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      change simplicialJoinInl _ _ ≫ belowCone P x = _
      rw [belowCone, boundCone_inl, Category.assoc, subposetInclusion_ι]
      rfl)

private theorem toComma_evaluation (P : L → Prop) (x : L) :
    simplicialJoinBifunctor.map (toComma P x ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      evaluateComma P x = belowCone P x := by
  rw [evaluateComma, PointwiseKanExtension.linkEvaluation_on_probe]
  simp [toComma]

private abbrev commaBase (P : L → Prop) (x : L) : comma P x ⟶ nerve L :=
  simplicialJoinInl _ _ ≫ evaluateComma P x

private def fromComma (P : L → Prop) (x : L) : comma P x ⟶ nerve (Below P x) :=
  (nervePosetHomEquiv _ _).symm
    ⟨fun v ↦ ⟨posetNerveEval (commaBase P x) v, by
      rw [commaBase, PointwiseKanExtension.linkEvaluation_inl]
      exact (mem_fullSubcategory_obj_zero (nerveProperty P)
        ((PointwiseKanExtension.linkProjection (fullSubcategory (nerve L) (nerveProperty P)).ι
          (SSet.yonedaEquiv.symm (nerveVertex x))).app (op ⦋0⦌) v).val).1
        ((PointwiseKanExtension.linkProjection (fullSubcategory (nerve L) (nerveProperty P)).ι
          (SSet.yonedaEquiv.symm (nerveVertex x))).app (op ⦋0⦌) v).property,
      by
        have h := (nervePosetJoinHomEquiv (comma P x) Δ[0] L (evaluateComma P x)).2
          v (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
        change posetNerveEval (commaBase P x) v ≤ posetNerveEval
          (simplicialJoinInr _ _ ≫ evaluateComma P x) _ at h
        rw [evaluateComma, PointwiseKanExtension.linkEvaluation_inr] at h
        rw [evalPoint] at h
        exact h⟩,
      fun e ↦ (nervePosetHomEquiv _ _ (commaBase P x)).2 e⟩

private theorem fromComma_inclusion (P : L → Prop) (x : L) :
    fromComma P x ≫ nerveMap (subtypeInclusionFunctor (P := fun y ↦ P y ∧ y ≤ x)) = commaBase P x := by
  apply nerve_poset_hom_ext
  intro v
  apply nerveEquiv.injective
  change posetNerveEval (fromComma P x ≫ nerveMap _) v = _
  rw [posetNerveEval_comp]
  change ((nervePosetHomEquiv _ _ (fromComma P x)).1 v).val = _
  rw [fromComma, Equiv.apply_symm_apply]
  rfl

private theorem comma_hom_ext (P : L → Prop) (x : L)
    {T : SSet.{u}} {f g : T ⟶ comma P x}
    (h : f ≫ commaBase P x = g ≫ commaBase P x) : f = g := by
  let i := (fullSubcategory (nerve L) (nerveProperty P)).ι
  let p := SSet.yonedaEquiv.symm (nerveVertex x)
  have hfg : f ≫ pullback.snd (simplicialOvercategoryProjection p) i =
      g ≫ pullback.snd (simplicialOvercategoryProjection p) i := by
    apply (cancel_mono i).1
    simpa only [Category.assoc, commaBase, evaluateComma, PointwiseKanExtension.linkEvaluation_inl] using h
  apply pullback.hom_ext _ hfg
  apply (simplicialOvercategoryHomEquiv p T).injective
  apply Subtype.ext
  rw [← PointwiseKanExtension.linkEvaluation_on_probe i p,
    ← PointwiseKanExtension.linkEvaluation_on_probe i p]
  apply nerve_poset_join_hom_ext
  · rw [← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality,
      simplicialJoinInl_naturality, Category.assoc, Category.assoc]
    exact h
  · rw [← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality,
      simplicialJoinInr_naturality]

private def commaIso (P : L → Prop) (x : L) : nerve (Below P x) ≅ comma P x where
  hom := toComma P x
  inv := fromComma P x
  hom_inv_id := by
    apply nerve_poset_hom_ext
    intro v
    apply nerveEquiv.injective
    apply Subtype.ext
    have e := congrArg (fun f : nerve (Below P x) ⟶ nerve L ↦ posetNerveEval f v)
      (show (toComma P x ≫ fromComma P x) ≫
          nerveMap (subtypeInclusionFunctor (P := fun y ↦ P y ∧ y ≤ x)) =
          𝟙 _ ≫ nerveMap (subtypeInclusionFunctor (P := fun y ↦ P y ∧ y ≤ x)) from by
        rw [Category.assoc, fromComma_inclusion, commaBase, ← Category.assoc,
          ← simplicialJoinInl_naturality, Category.assoc, toComma_evaluation, belowCone,
          boundCone_inl, Category.id_comp])
    rw [posetNerveEval_comp, posetNerveEval_comp] at e
    exact e
  inv_hom_id := by
    apply comma_hom_ext P x
    rw [Category.assoc, commaBase, ← Category.assoc (toComma P x),
      ← simplicialJoinInl_naturality, Category.assoc, toComma_evaluation, belowCone,
      boundCone_inl, fromComma_inclusion, Category.id_comp]

open PointwiseKanExtension

private abbrev IsColimitAt {C : SSet.{u}} (F : nerve L ⟶ C) (P : L → Prop) (x : L) :=
  IsColimitDiagram (evaluateComma P x ≫ F)

private theorem absolute {K C E : SSet.{u}} (ht : Limits.IsTerminal E) (p : C ⟶ E)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    PointwiseKanExtension.IsRelativeColimitDiagram p c ↔ IsColimitDiagram c :=
  (isRelativeColimitDiagram_iff_rlp p c).trans
    ((isRelativeColimitDiagram_iff_shared p c).symm.trans
      (isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal ht p c))

private theorem good_iff_below {C : SSet.{u}} [C.Quasicategory]
    (F : nerve L ⟶ C) (P : L → Prop) (x : L) :
    IsColimitAt F P x ↔ IsColimitDiagram (belowCone P x ≫ F) := by
  rw [IsColimitAt, isColimitDiagram_restrict_iff (isCofinal_of_isIso (commaIso P x).hom),
    ← Category.assoc]
  exact iff_of_eq (congrArg (fun f ↦ IsColimitDiagram (f ≫ F)) (toComma_evaluation P x))

private theorem good_of_included {C : SSet.{u}} [C.Quasicategory]
    (F : nerve L ⟶ C) {P : L → Prop} {x : L} (hx : P x) :
    IsColimitAt F P x := by
  let t := stdSimplex.isTerminalObj₀.from C
  let : InnerFibration t := (quasicategory_iff_of_isTerminal t stdSimplex.isTerminalObj₀).1 inferInstance
  apply (absolute stdSimplex.isTerminalObj₀ t _).1
  apply isRelativeColimitDiagram_inducedCommaCone_of_included (P := nerveProperty P)
    (p := t) F (nerveVertex x)
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ :=
    SimplexCategory.Hom.ext_zero_left _ _ rfl
  simp [vertexAt, h, nerveProperty_mk, hx]

private theorem maxVertex_mono {n : ℕ} (f : (Δ[n] : SSet.{u}) ⟶ nerve L)
    (v : (Δ[n] : SSet.{u}) _⦋0⦌) :
    posetNerveEval f v ≤ posetNerveEval f (stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
  let a : ComposableArrows L n := SSet.yonedaEquiv f
  have he (k : Fin (n + 1)) :
      posetNerveEval f (stdSimplex.obj₀Equiv.symm k) = a.obj k := by
    change nerveEquiv (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k)) = a.obj k
    nth_rw 1 [show f = SSet.yonedaEquiv.symm a from (Equiv.symm_apply_apply _ _).symm]
    rfl
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  rw [he, he]
  exact leOfHom (a.map (homOfLE (Fin.le_last k)))

private theorem rightFibration_downward (P : L → Prop)
    (hP : ∀ ⦃x y⦄, x ≤ y → P y → P x) :
    IsRightFibration (fullSubcategory (nerve L) (nerveProperty P)).ι := by
  intro n i hi
  constructor
  intro f g sq
  have hmax : P (posetNerveEval g (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))) := by
    let k := horn.ι i (0 : Fin (n + 2)) hi.ne
    have hcomp : k ≫ f ≫ (fullSubcategory (nerve L) (nerveProperty P)).ι =
        stdSimplex.δ (0 : Fin (n + 2)) ≫ g := by
      rw [sq.w, ← Category.assoc, horn.ι_ι]
    have hv : (stdSimplex.δ (0 : Fin (n + 2))).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm (Fin.last n)) =
        stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)) := by
      apply stdSimplex.ext
      intro j
      obtain rfl : j = 0 := Fin.eq_zero j
      rfl
    rw [← hv]
    change P (posetNerveEval (stdSimplex.δ 0 ≫ g) (stdSimplex.obj₀Equiv.symm (Fin.last n)))
    rw [← hcomp]
    exact (mem_fullSubcategory_obj_zero (nerveProperty P) _).1
      (((k ≫ f).app _ (stdSimplex.obj₀Equiv.symm (Fin.last n))).property)
  let g' := SSet.Subcomplex.lift g (range_le_fullSubcategory_of_vertices (nerveProperty P) g
    (fun v ↦ hP (maxVertex_mono g v) hmax))
  exact ⟨⟨g', (cancel_mono (fullSubcategory (nerve L) (nerveProperty P)).ι).1
    (by rw [Category.assoc, Subcomplex.lift_ι, sq.w]), Subcomplex.lift_ι _ _⟩⟩

private theorem commaBase_le (P : L → Prop) (x : L) (v : (comma P x) _⦋0⦌) :
    posetNerveEval (commaBase P x) v ≤ x := by
  rw [← fromComma_inclusion, posetNerveEval_comp]
  exact (posetNerveEval (fromComma P x) v).property.2

private theorem good_transitivity {C : SSet.{u}} [C.Quasicategory]
    (F : nerve L ⟶ C) {P Q : L → Prop} (hPQ : ∀ y, P y → Q y)
    (hQ : ∀ ⦃y z⦄, y ≤ z → Q z → Q y) (x : L)
    (hmid : ∀ y, y ≤ x → Q y → IsColimitAt F P y) :
    IsColimitAt F Q x ↔ IsColimitAt F P x := by
  let t := stdSimplex.isTerminalObj₀.from C
  let : InnerFibration t := (quasicategory_iff_of_isTerminal t stdSimplex.isTerminalObj₀).1 inferInstance
  apply (absolute stdSimplex.isTerminalObj₀ t _).symm.trans
  apply Iff.trans _ (absolute stdSimplex.isTerminalObj₀ t _)
  apply isRelativeColimitDiagram_inducedCommaCone_iff_of_middleExtensionAt
    (P₀ := nerveProperty P) (P₁ := nerveProperty Q) (fun y ↦ hPQ _) F t (nerveVertex x)
  intro v
  let i := (fullSubcategory (nerve L) (nerveProperty Q)).ι
  let a := (linkProjection i (SSet.yonedaEquiv.symm (nerveVertex x))).app (op ⦋0⦌) v
  let y := posetNerveEval (commaBase Q x) v
  have hy : i.app (op ⦋0⦌) a = nerveVertex y := by
    change _ = nerveVertex (posetNerveEval
      (simplicialJoinInl _ _ ≫ linkEvaluation i (SSet.yonedaEquiv.symm (nerveVertex x))) v)
    rw [linkEvaluation_inl]
    exact (nerveEquiv.symm_apply_apply _).symm
  have hqy : Q y := by
    apply (nerveProperty_mk Q y).1
    rw [← hy]
    exact (mem_fullSubcategory_obj_zero (nerveProperty Q) a.val).1 a.property
  have hh : IsColimitAt F P y := hmid y (commaBase_le Q x v) hqy
  change IsColimitDiagram (inducedCommaCone (nerveProperty P) F (nerveVertex y)) at hh
  rw [← hy] at hh
  let k := commaProjection i (nerveProperty P) a
  have hk : IsCofinal k := isCofinal_of_trivialKanFibrations
    (trivialKanFibrations_commaProjection i (rightFibration_downward Q hQ) (nerveProperty P) a)
  apply (absolute stdSimplex.isTerminalObj₀ t _).2
  rw [← commaProjection_inducedCone i (nerveProperty P) F a]
  exact (isColimitDiagram_restrict_iff hk _).1 hh

private theorem good_congr {C : SSet.{u}} [C.Quasicategory] (F : nerve L ⟶ C)
    (x : L) {P Q : L → Prop} (h : ∀ y ≤ x, P y ↔ Q y) :
    IsColimitAt F P x ↔ IsColimitAt F Q x := by
  let e : Below P x ≃o Below Q x :=
    { toFun := fun y ↦ ⟨y.val, (h _ y.property.2).1 y.property.1, y.property.2⟩
      invFun := fun y ↦ ⟨y.val, (h _ y.property.2).2 y.property.1, y.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let v := nerveMap e.monotone.functor
  have hv : IsIso v := by
    refine ⟨nerveMap e.symm.monotone.functor, ?_, ?_⟩
    · apply nerve_poset_hom_ext; intro k; obtain ⟨k, rfl⟩ := nerveVertex_surjective k; rfl
    · apply nerve_poset_hom_ext; intro k; obtain ⟨k, rfl⟩ := nerveVertex_surjective k; rfl
  rw [good_iff_below, good_iff_below, isColimitDiagram_restrict_iff (isCofinal_of_isIso v),
    ← Category.assoc]
  apply iff_of_eq
  apply congrArg (fun c ↦ IsColimitDiagram (c ≫ F))
  apply nerve_poset_join_hom_ext
  · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, belowCone, boundCone_inl,
      belowCone, boundCone_inl]
    rfl
  · rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, belowCone,
      boundCone_inr, belowCone, boundCone_inr]

end Poset

section Lattice

variable {L : Type u} [Lattice L]

private def squareValue (a b : L) (p : SquarePoset.{u}) : L :=
  (if p.down.1 = 1 then a else a ⊓ b) ⊔ (if p.down.2 = 1 then b else a ⊓ b)

private def latticeSquareFunctor (a b : L) : SquarePoset.{u} ⥤ L :=
  (show Monotone (squareValue a b) from by
    intro p q hpq
    unfold squareValue
    apply sup_le_sup
    · by_cases h : p.down.1 = 1
      · have h' : q.down.1 = 1 := le_antisymm (Fin.le_last _) (h ▸ hpq.1)
        simp [h, h']
      · by_cases h' : q.down.1 = 1 <;> simp [h, h', inf_le_left]
    · by_cases h : p.down.2 = 1
      · have h' : q.down.2 = 1 := le_antisymm (Fin.le_last _) (h ▸ hpq.2)
        simp [h, h']
      · by_cases h' : q.down.2 = 1 <;> simp [h, h', inf_le_right]).functor

/-- The square with initial corner `a ⊓ b` and final corner `a ⊔ b`. -/
def latticeSquare (a b : L) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ nerve L :=
  squareIsoNerve.hom ≫ nerveMap (latticeSquareFunctor a b)

/-- The join square of a lattice is a pushout in its nerve, along the original order maps. -/
theorem isPushoutSquare_latticeSquare (a b : L) : IsPushoutSquare (latticeSquare a b) := by
  rw [isPushoutSquare_nerve_iff]
  change IsLUB {squareValue a b ⟨(1, 0)⟩, squareValue a b ⟨(0, 1)⟩}
    (squareValue a b ⟨(1, 1)⟩)
  simpa [squareValue, inf_le_left, inf_le_right] using (isLUB_pair (a := a) (b := b))

private def pairCover (a b : L) (x : L) : Prop := x ≤ a ∨ x ≤ b

private abbrev asSquare (s : SpanPoset.{u}) : SquarePoset.{u} := ⟨s.down.val⟩

private def spanFunctor {a b x : L} (ha : a ≤ x) (hb : b ≤ x) :
    SpanPoset.{u} ⥤ Below (pairCover a b) x where
  obj s := ⟨squareValue a b (asSquare s), by
    rcases s with ⟨⟨⟨i, j⟩, h⟩⟩
    fin_cases i <;> fin_cases j
    · exact ⟨Or.inl (by simp [squareValue, inf_le_left]), by
        simpa [squareValue] using (inf_le_left.trans ha : a ⊓ b ≤ x)⟩
    · exact ⟨Or.inr (by simp [squareValue, inf_le_right]), by
        simpa [squareValue, inf_le_right] using hb⟩
    · exact ⟨Or.inl (by simp [squareValue, inf_le_left]), by
        simpa [squareValue, inf_le_left] using ha⟩
    · exact (h rfl).elim⟩
  map h := homOfLE (leOfHom ((latticeSquareFunctor a b).map (homOfLE (leOfHom h))))

private def chooseSpan {a b x : L} (y : Below (pairCover a b) x) : SpanPoset.{u} := by
  classical
  exact if y.val ≤ a then
    if y.val ≤ b then ⟨⟨(0, 0), by decide⟩⟩ else ⟨⟨(1, 0), by decide⟩⟩
  else ⟨⟨(0, 1), by decide⟩⟩

private theorem chooseSpan_le_iff {a b x : L} (ha : a ≤ x) (hb : b ≤ x)
    (y : Below (pairCover a b) x) (s : SpanPoset.{u}) :
    chooseSpan y ≤ s ↔ y ≤ (spanFunctor ha hb).obj s := by
  rcases s with ⟨⟨⟨i, j⟩, h⟩⟩
  change chooseSpan y ≤ _ ↔ y.val ≤ squareValue a b _
  have hy : y.val ≤ a ∨ y.val ≤ b := y.property.1
  fin_cases i <;> fin_cases j
  · by_cases h₁ : y.val ≤ a <;> by_cases h₂ : y.val ≤ b <;>
      simp [chooseSpan, h₁, h₂, squareValue, le_inf_iff]
  · by_cases h₁ : y.val ≤ a <;> by_cases h₂ : y.val ≤ b <;>
      simp [chooseSpan, h₁, h₂, squareValue, inf_le_right] at hy ⊢
  · by_cases h₁ : y.val ≤ a <;> by_cases h₂ : y.val ≤ b <;>
      simp [chooseSpan, h₁, h₂, squareValue, inf_le_left] at hy ⊢
  · exact (h rfl).elim

private theorem cofinal_spanFunctor {a b x : L} (ha : a ≤ x) (hb : b ≤ x) :
    IsCofinal (nerveMap (spanFunctor ha hb)) := by
  rw [isCofinal_nerveMap_iff]
  intro y
  let s := chooseSpan y
  let i : StructuredArrow y (spanFunctor ha hb) :=
    StructuredArrow.mk (homOfLE ((chooseSpan_le_iff ha hb y s).1 le_rfl))
  exact isWeaklyContractible_nerve_of_isInitial (c := i) (Limits.IsInitial.ofUniqueHom
    (fun z ↦ StructuredArrow.homMk
      (homOfLE ((chooseSpan_le_iff ha hb y z.right).2 (leOfHom z.hom)))
      (Subsingleton.elim _ _))
    (fun _ _ ↦ by ext; exact Subsingleton.elim _ _))

private theorem restrictSquare {a b x : L} (ha : a ≤ x) (hb : b ≤ x)
    (hx : a ⊔ b = x) :
    simplicialJoinBifunctor.map
        ((horn20IsoNerveSpan.hom ≫ nerveMap (spanFunctor ha hb)) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      belowCone (pairCover a b) x = horn20RightConeIsoSquare.hom ≫ latticeSquare a b := by
  apply nerve_poset_join_hom_ext
  · have he := congrArg (fun k ↦ k ≫ nerveMap (latticeSquareFunctor a b))
      horn20RightConeIsoSquare_hom_inl
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, belowCone, boundCone_inl]
    rw [latticeSquare]
    simp only [Category.assoc] at he ⊢
    rw [he]
    rfl
  · have he := congrArg (fun k ↦ k ≫ nerveMap (latticeSquareFunctor a b))
      horn20RightConeIsoSquare_hom_inr
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, belowCone, boundCone_inr,
      latticeSquare]
    simp only [Category.assoc] at he ⊢
    rw [he]
    subst x
    apply nerve_poset_hom_ext
    intro v
    apply nerveEquiv.injective
    change posetNerveEval (SSet.yonedaEquiv.symm (nerveVertex (a ⊔ b))) v =
      posetNerveEval (SSet.const (nerveVertex (⟨(1, 1)⟩ : SquarePoset.{u})) ≫ _) v
    rw [evalPoint, posetNerveEval_comp]
    simp [posetNerveEval, latticeSquareFunctor, squareValue, SSet.const]

private theorem binary {C : SSet.{u}} [C.Quasicategory] (F : nerve L ⟶ C)
    (a b : L) (h : IsPushoutSquare (latticeSquare a b ≫ F)) :
    IsColimitAt F (pairCover a b) (a ⊔ b) := by
  let g := horn20IsoNerveSpan.hom ≫ nerveMap (spanFunctor
    (x := a ⊔ b) le_sup_left le_sup_right)
  have hg : IsCofinal g := (isCofinal_of_isIso horn20IsoNerveSpan.hom).comp
    (cofinal_spanFunctor le_sup_left le_sup_right)
  rw [good_iff_below, isColimitDiagram_restrict_iff hg, ← Category.assoc]
  exact (congrArg (fun k ↦ IsColimitDiagram (k ≫ F))
    (restrictSquare (x := a ⊔ b) le_sup_left le_sup_right rfl)).symm.mp
      (by simpa only [IsPushoutSquare, ← Category.assoc] using h)

end Lattice

section FiniteCover

variable {L : Type u} [DistribLattice L] [OrderBot L]
variable {C : SSet.{u}} [C.Quasicategory] (F : nerve L ⟶ C)

omit [OrderBot L] in
private theorem binary_at (h : ∀ a b : L, IsPushoutSquare (latticeSquare a b ≫ F))
    {a b x : L} (hx : x ≤ a ⊔ b) :
    IsColimitAt F (pairCover a b) x := by
  have he : (x ⊓ a) ⊔ (x ⊓ b) = x := by
    rw [← inf_sup_left, inf_eq_left.2 hx]
  have hb := binary F (x ⊓ a) (x ⊓ b) (h _ _)
  rw [he] at hb
  exact (good_congr F x (P := pairCover a b) (Q := pairCover (x ⊓ a) (x ⊓ b)) (by
    intro y hy
    simp [pairCover, le_inf_iff, hy])).2 hb

private theorem good_bottom {P : L → Prop}
    (h : LeanFormalizations.Quasicategories.IsInitial C (F.app (op ⦋0⦌) (nerveVertex ⊥))) :
    IsColimitAt F P ⊥ := by
  by_cases hb : P ⊥
  · exact good_of_included F hb
  · rw [good_iff_below]
    have hi : Limits.IsInitial (nerve (Below P (⊥ : L))) :=
      SSet.isInitialOfNotNonempty (by
        intro hv
        obtain ⟨v, _⟩ := nerveVertex_surjective hv.some
        exact hb ((le_bot_iff.1 v.property.2) ▸ v.property.1))
    apply (isColimitDiagram_iff_isInitial_of_isInitial hi _).2
    rw [belowCone, boundCone_inr_assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact h

private theorem good_of_finset
    (hb : LeanFormalizations.Quasicategories.IsInitial C
      (F.app (op ⦋0⦌) (nerveVertex ⊥)))
    (hsq : ∀ a b : L, IsPushoutSquare (latticeSquare a b ≫ F))
    (P : L → Prop) (hP : ∀ ⦃y z⦄, y ≤ z → P z → P y)
    (s : Finset L) (hPmem : ∀ y ∈ s, P y) (x : L) (hx : x ≤ s.sup id) :
    IsColimitAt F P x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have hx' : x = ⊥ := le_bot_iff.1 hx
    subst x
    exact good_bottom F hb
  | @insert a s ha ih =>
    let b := s.sup id
    have hxab : x ≤ a ⊔ b := by simpa [b, Finset.sup_insert] using hx
    have hPa : P a := hPmem a (Finset.mem_insert_self a s)
    have hPs : ∀ y ∈ s, P y := fun y hy ↦ hPmem y (Finset.mem_insert_of_mem hy)
    let Q : L → Prop := fun y ↦ P y ∨ y ≤ b
    have hQ : ∀ ⦃y z⦄, y ≤ z → Q z → Q y := fun {_ _} h ↦
      Or.imp (hP h) (h.trans ·)
    have hR : ∀ y, pairCover a b y → Q y := fun y ↦ Or.imp (fun hy ↦ hP hy hPa) id
    apply (good_transitivity F (fun _ ↦ Or.inl) hQ x (by
      intro y _ hy
      rcases hy with hy | hy
      · exact good_of_included F hy
      · exact ih hPs y hy)).1
    exact (good_transitivity F hR hQ x (fun y hy _ ↦ binary_at F hsq (hy.trans hxab))).2
      (binary_at F hsq hxab)

end FiniteCover


/-- Probing the actual outgoing comma evaluates the join classified by the probe. -/
theorem coLinkEvaluation_on_probe {A B S T : SSet.{u}} (i : A ⟶ B) (p : S ⟶ B)
    (f : T ⟶ PointwiseKanExtension.relativeCoLink i p) :
    simplicialJoinBifunctor.map (𝟙 S ×ₘ f) ≫ PointwiseKanExtension.coLinkEvaluation i p =
      (simplicialUndercategoryHomEquiv p T (f ≫ pullback.fst _ _)).val :=
  (simplicialUndercategoryHomEquiv_naturality p f (pullback.fst _ _)).symm

section Opposition

open PointwiseKanExtension

private abbrev doubleOp {B : SSet.{u}} : B ≅ B.op.op :=
  (SSet.opFunctorCompOpFunctorIso.app B).symm

private def doubleOpSubcategory {B : SSet.{u}} (P : ObjectProperty B.HomotopyCategory) :
    (fullSubcategory B P : SSet.{u}) ≅
      (fullSubcategory B.op.op (oppositeObjectProperty (oppositeObjectProperty P)) : SSet.{u}) :=
  doubleOp ≪≫ SSet.opFunctor.mapIso (fullSubcategoryOppositeIso P) ≪≫
    fullSubcategoryOppositeIso (oppositeObjectProperty P)

private theorem doubleOpSubcategory_ι {B : SSet.{u}} (P : ObjectProperty B.HomotopyCategory) :
    (doubleOpSubcategory P).hom ≫
        (fullSubcategory B.op.op (oppositeObjectProperty (oppositeObjectProperty P))).ι =
      (fullSubcategory B P).ι ≫ (doubleOp (B := B)).hom := by
  simp only [doubleOpSubcategory, Iso.trans_hom, Category.assoc, fullSubcategoryOppositeIso_hom_ι,
    Functor.mapIso_hom, ← Functor.map_comp]
  exact SSet.opFunctorCompOpFunctorIso.inv.naturality _ |>.symm

private theorem rightKan_of_good {L : Type u} [PartialOrder L] {C : SSet.{u}} [C.Quasicategory]
    (F : (nerve L).op ⟶ C) (P : L → Prop)
    (h : ∀ x : L, IsColimitAt ((doubleOp (B := nerve L)).hom ≫ SSet.opFunctor.map F) P x) :
    IsPointwiseRightKan (oppositeObjectProperty (nerveProperty P)) F := by
  let B := nerve L
  let Q := nerveProperty P
  let R := oppositeObjectProperty Q
  let S := oppositeObjectProperty R
  let t := terminal.from C
  let q := SSet.opFunctor.map t
  let F' := SSet.opFunctor.map F
  let e := doubleOp (B := B)
  let e₀ := doubleOpSubcategory Q
  have ht : IsTerminal ((⊤_ SSet.{u}).op) :=
    terminalIsTerminal.isTerminalObj SSet.opFunctor
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : ((⊤_ SSet.{u}).op).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) ht).2 ⟨innerFibrations.id_mem _⟩
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : InnerFibration q := (quasicategory_iff_of_isTerminal q ht).1 inferInstance
  let : B.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : B.op.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let G := e.hom ≫ F'
  have G_good : IsPointwiseRelativeLeftKanExtension Q ((fullSubcategory B Q).ι ≫ G)
      q (G ≫ q) G := by
    refine ⟨rfl, rfl, ?_⟩
    intro x
    obtain ⟨x, rfl⟩ := nerveVertex_surjective x
    exact (absolute ht q _).2 (h x)
  have F_good : IsPointwiseRelativeLeftKanExtension S ((fullSubcategory B.op.op S).ι ≫ F')
      q (F' ≫ q) F' :=
    (isPointwiseRelativeLeftKanExtension_iff_of_categoricalEquivalences
      (g := e.hom) (g₀ := e₀.hom) (F := G) (F' := F') (p := q) (p' := q)
      (d := 𝟙 _) (e := 𝟙 _) (doubleOpSubcategory_ι Q).symm (Category.comp_id _) (by simp)
      (categoricalEquivalences.of_isIso _) (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.of_isIso _) (categoricalEquivalences.of_isIso _)).1 G_good
  apply (isPointwiseRightKan_iff_isPointwiseRelativeRightKanExtension R F).2
  refine ⟨rfl, terminal.hom_ext _ _, fun x ↦ ?_⟩
  apply (isRelativeLimitDiagram_iff_oppositeRightCommaCone R t _).2
  rw [oppositeRightCommaCone_induced]
  exact F_good.pointwise _

variable {L : Type u} [Lattice L]

/-- The square in the opposite nerve with arrows from the join to each operand
and from each operand to their meet. -/
def oppositeLatticeSquare (a b : L) :
    ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ (nerve L).op :=
  squareOpIso.inv ≫ SSet.opFunctor.map (latticeSquare a b)

private theorem squareDoubleOp :
    squareOpIso.{u}.inv ≫ SSet.opFunctor.map squareOpIso.{u}.inv =
      (doubleOp (B := (Δ[1] : SSet.{u}) ⊗ Δ[1])).hom := by
  apply (cancel_mono ((doubleOp (B := (Δ[1] : SSet.{u}) ⊗ Δ[1])).inv ≫
    squareIsoNerve.hom)).1
  apply nerve_poset_hom_ext
  rintro ⟨p, q⟩
  obtain ⟨p, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective p
  obtain ⟨q, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective q
  fin_cases p <;> fin_cases q <;> rfl

theorem oppositeLatticeSquare_pullback_iff {C : SSet.{u}} (F : (nerve L).op ⟶ C) (a b : L) :
    IsPullbackSquare (oppositeLatticeSquare a b ≫ F) ↔
      IsPushoutSquare (latticeSquare a b ≫
        (SSet.opFunctorCompOpFunctorIso.inv.app _ ≫ SSet.opFunctor.map F)) := by
  rw [isPullbackSquare_iff_isPushoutSquare_op, Functor.map_comp, oppositeLatticeSquare,
    Functor.map_comp, ← Category.assoc, ← Category.assoc (squareOpIso.inv), squareDoubleOp]
  have h := SSet.opFunctorCompOpFunctorIso.inv.naturality (latticeSquare a b)
  change latticeSquare a b ≫ (doubleOp (B := nerve L)).hom =
    (doubleOp (B := (Δ[1] : SSet.{u}) ⊗ Δ[1])).hom ≫
      SSet.opFunctor.map (SSet.opFunctor.map (latticeSquare a b)) at h
  rw [← h, Category.assoc]
  rfl

/-- The opposite lattice square is the corresponding pullback in the opposite nerve. -/
theorem isPullbackSquare_oppositeLatticeSquare (a b : L) :
    IsPullbackSquare (oppositeLatticeSquare a b) := by
  have h := (oppositeLatticeSquare_pullback_iff (𝟙 ((nerve L).op)) a b)
  rw [Category.comp_id] at h
  apply h.2
  change IsPushoutSquare (latticeSquare a b ≫
    ((doubleOp (B := nerve L)).hom ≫ SSet.opFunctor.map (𝟙 (nerve L).op)))
  rw [CategoryTheory.Functor.map_id, Category.comp_id, IsPushoutSquare, ← Category.assoc]
  let e := doubleOp (B := nerve L)
  let A := (Δ[0] : SSet.{u})
  let t := stdSimplex.isTerminalObj₀.from (nerve L)
  let t' := stdSimplex.isTerminalObj₀.from (nerve L).op.op
  let : (nerve L).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : (nerve L).op.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : InnerFibration t := (quasicategory_iff_of_isTerminal t stdSimplex.isTerminalObj₀).1 inferInstance
  let : InnerFibration t' := (quasicategory_iff_of_isTerminal t' stdSimplex.isTerminalObj₀).1 inferInstance
  apply (isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ t' _).1
  apply (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_categoricalEquivalences
    (p := t) (p' := t') (f := e.hom) (g := 𝟙 A) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (categoricalEquivalences.of_isIso _) (categoricalEquivalences.of_isIso _) _).1
  exact (isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ t _).2
    (isPushoutSquare_latticeSquare a b)

end Opposition

section Topological

open PointwiseKanExtension

variable {X : Type u} [TopologicalSpace X] [QuasiSeparatedSpace X]

/-- The distributive lattice operations on compact opens are the actual intersection and union. -/
scoped instance compactOpensDistribLattice : DistribLattice (CompactOpens X) where
  toPartialOrder := CompactOpens.instPartialOrder
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_sup_left := fun _ _ ↦ le_sup_left
  le_sup_right := fun _ _ ↦ le_sup_right
  sup_le := fun _ _ _ ↦ sup_le
  inf_le_left := fun _ _ ↦ inf_le_left
  inf_le_right := fun _ _ ↦ inf_le_right
  le_inf := fun _ _ _ ↦ le_inf
  le_sup_inf := fun a b c ↦ by
    change ((↑((a ⊔ b) ⊓ (a ⊔ c)) : Set X) ⊆ ↑(a ⊔ (b ⊓ c)))
    simp only [CompactOpens.coe_inf, CompactOpens.coe_sup, Set.union_inter_distrib_left]
    exact Set.Subset.rfl

/-- Subordination to a compact-open cover, using the original open inclusions. -/
@[expose] def Subordinate (W : Set (CompactOpens X)) (U : CompactOpens X) : Prop :=
  ∃ V ∈ W, U ≤ V

omit [QuasiSeparatedSpace X] in
private theorem subordinate_downward (W : Set (CompactOpens X))
    {U V : CompactOpens X} (h : U ≤ V) :
    Subordinate W V → Subordinate W U := fun ⟨V', hV', hle⟩ ↦ ⟨V', hV', h.trans hle⟩

omit [QuasiSeparatedSpace X] in
private theorem has_finite_cover (W : Set (CompactOpens X))
    (hW : ∀ x : X, ∃ U ∈ W, x ∈ (U : Set X)) (U : CompactOpens X) :
    ∃ s : Finset (CompactOpens X), (∀ V ∈ s, V ∈ W) ∧ U ≤ s.sup id := by
  classical
  obtain ⟨s, hs⟩ := U.isCompact.elim_finite_subcover (fun V : W ↦ (V.val : Set X))
    (fun V ↦ V.val.isOpen) (by
      intro x _
      obtain ⟨V, hV, hx⟩ := hW x
      exact Set.mem_iUnion.2 ⟨⟨V, hV⟩, hx⟩)
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro V hV
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hV
    exact w.property
  · intro x hx
    obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.1 (hs hx)
    exact (show w.val ≤ (s.image Subtype.val).sup id from
      Finset.le_sup (f := id) (Finset.mem_image_of_mem Subtype.val hw)) hxw

/-- **HTT Lemma 7.3.5.1.** A presheaf on the compact opens of a coherent space
that sends the empty open to a final object and binary unions to the
contravariant pullback square is the pointwise right Kan extension of
its restriction to the opens subordinate to any compact-open cover.

The proof only uses the quasi-separatedness part of coherence and
compactness of each member of the indexing poset. -/
theorem isPointwiseRightKan_compactOpenCover {C : SSet.{u}} [C.Quasicategory]
    (F : (nerve (CompactOpens X)).op ⟶ C) (W : Set (CompactOpens X))
    (hW : ∀ x : X, ∃ U ∈ W, x ∈ (U : Set X))
    (hEmpty : LeanFormalizations.Quasicategories.IsFinal C
      (F.app (op ⦋0⦌) (SSet.opObjEquiv.symm (nerveVertex ⊥))))
    (hPair : ∀ U V : CompactOpens X, IsPullbackSquare (oppositeLatticeSquare U V ≫ F)) :
    IsPointwiseRightKan (oppositeObjectProperty (nerveProperty (Subordinate W))) F := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let G := (doubleOp (B := nerve (CompactOpens X))).hom ≫ SSet.opFunctor.map F
  have hb : LeanFormalizations.Quasicategories.IsInitial C.op
      (G.app (op ⦋0⦌) (nerveVertex ⊥)) :=
    hEmpty.map_iso (doubleOp (B := C))
  have hs (U V : CompactOpens X) : IsPushoutSquare (latticeSquare U V ≫ G) :=
    (oppositeLatticeSquare_pullback_iff F U V).1 (hPair U V)
  apply rightKan_of_good F (Subordinate W)
  intro x
  obtain ⟨s, hmem, hx⟩ := has_finite_cover W hW x
  exact good_of_finset G hb hs (Subordinate W) (fun {_ _} h ↦ subordinate_downward W h)
    s (fun y hy ↦ ⟨y, hmem y hy, le_rfl⟩) x hx

end Topological

end

end HigherToposTheory.CompactOpenCover
