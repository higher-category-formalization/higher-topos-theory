module

public import HigherToposTheory.Chapter1.HomotopyPullback
public import HigherToposTheory.Chapter3.ContravariantHomotopyPullback
import all HigherToposTheory.Chapter2.LocallyCartesianConsequences
public import HigherToposTheory.Chapter5.CompactLeftFibrationLimits
import all HigherToposTheory.Chapter5.CompactLeftFibrationLimits
public import HigherToposTheory.Chapter7.CompactArrowCommaSegalRepresentation
public import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import HigherToposTheory.Chapter6.PresheafRightAdjoints
import HigherToposTheory.Chapter6.LeftFibrationUniqueness
import HigherToposTheory.Chapter6.SimplicialObjectFaceSquare
import HigherToposTheory.Chapter6.ToposFibrations
import all HigherToposTheory.Chapter6.PresheafLeftExactness
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Category.ULift

/-!
# Homotopy pullbacks of compact comma cores

The two endpoint maps of a Segal gluing determine the full pullback diagram in the
contravariant model over the original parameter topos.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {E B K L M N : SSet.{u}} [B.Quasicategory] {p : E ⟶ B}
variable {f : K ⟶ L} {g : K ⟶ M} {i : L ⟶ N} {j : M ⟶ N}

open scoped SSet.modelCategoryQuillen in
private theorem fibration_relativeDiagramCores_map_fiber
    (hp : IsCartesianFibration p) (f : K ⟶ L) [Mono f] (v : Δ[0] ⟶ B) :
    Fibration ((Over.pullback v ⋙ Over.forget _).map ((relativeDiagramCores hp).map f.op)) := by
  change Fibration (baseChangeMap (relativeDiagramCoreRestrict_base hp f) v)
  exact fibration_relativeDiagramCoreRestrict_fiber hp f v

/-- With a monomorphism on one side of the shape gluing, the original strict core
pullback computes the contravariant homotopy pullback. The comparison tracks both
of the original restrictions into the given replacement cospan. -/
theorem contravariantHomotopyPullback_relativeDiagramCores_of_isPushout
    (hp : IsCartesianFibration p) (h : IsPushout f g i j) [Mono f]
    [ModelCategory (Over B)]
    (hW : weakEquivalences (Over B) = contravariantHEquivalences B)
    (hF : fibrations (Over B) = contravariantHFibrations B)
    {X' Y' Z' : Over B} {p' : X' ⟶ Z'} {q' : Y' ⟶ Z'}
    [Fibration p'] [Fibration q'] [IsFibrant Z']
    (a : (relativeDiagramCores hp).obj (op L) ⟶ X')
    (b : (relativeDiagramCores hp).obj (op M) ⟶ Y')
    (c : (relativeDiagramCores hp).obj (op K) ⟶ Z')
    [WeakEquivalence a] [WeakEquivalence b] [WeakEquivalence c]
    (ha : a ≫ p' = (relativeDiagramCores hp).map f.op ≫ c)
    (hb : b ≫ q' = (relativeDiagramCores hp).map g.op ≫ c) :
    let D := relativeDiagramCores hp
    ∃ comparison : D.obj (op N) ⟶ pullback p' q',
      comparison ≫ pullback.fst p' q' = D.map i.op ≫ a ∧
      comparison ≫ pullback.snd p' q' = D.map j.op ≫ b ∧
      weakEquivalences (Over B) comparison := by
  let D := relativeDiagramCores hp
  have hRight (K : SSet.{u}) : rightFibrations (D.obj (op K)).hom :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_relativeDiagramCoreBase hp K)
  have hFib := fibration_relativeDiagramCores_map_fiber hp f
  let sq := isPullback_relativeDiagramCores_over_of_isPushout hp h
  let sq' := (Over.forget B).map_isPullback sq
  exact ⟨_, contravariantHomotopyPullback_of_vertexFiberFibrations hW hF sq'
    (hRight N) (hRight L) (hRight M) (hRight K) hFib a b c ha hb⟩

/-- In any contravariant model over the original base, a mono gluing of shapes
gives a homotopy pullback of the actual relative diagram cores. This uses a
fibrant cospan resolution of the given two restrictions. -/
theorem isHomotopyPullback_relativeDiagramCores_of_isPushout
    (hp : IsCartesianFibration p) (h : IsPushout f g i j) [Mono f]
    [ModelCategory (Over B)]
    (hW : weakEquivalences (Over B) = contravariantHEquivalences B)
    (hF : fibrations (Over B) = contravariantHFibrations B) :
    IsHomotopyPullback (isPullback_relativeDiagramCores_over_of_isPushout hp h).toCommSq := by
  let D := relativeDiagramCores hp
  let sq := isPullback_relativeDiagramCores_over_of_isPushout hp h
  let R := FibrantCospanResolution.ofCospan (D.map f.op) (D.map g.op)
  let : Fibration R.f := R.fibration_f
  let : Fibration R.g := R.fibration_g
  let : IsFibrant R.base := R.fibrant_base
  let : WeakEquivalence R.i := R.weakEquivalence_i
  let : WeakEquivalence R.j := R.weakEquivalence_j
  let : WeakEquivalence R.k := R.weakEquivalence_k
  obtain ⟨cmp, h₁, h₂, hw⟩ := contravariantHomotopyPullback_relativeDiagramCores_of_isPushout
    hp h hW hF R.i R.j R.k R.i_f R.j_g
  apply (isHomotopyPullback_iff sq.toCommSq R).2
  have e : R.comparison sq.toCommSq = cmp := by
    apply pullback.hom_ext
    · exact (R.comparison_fst sq.toCommSq).trans h₁.symm
    · exact (R.comparison_snd sq.toCommSq).trans h₂.symm
  exact (weakEquivalence_iff _).2 (e ▸ hw)

omit [B.Quasicategory] in
private theorem isHomotopyPullback_map_overOp {W X Y Z : Over B}
    {a : W ⟶ X} {b : W ⟶ Y} {l : X ⟶ Z} {r : Y ⟶ Z} (sq : CommSq a b l r)
    [ModelCategory (Over B)] [ModelCategory (Over B.op)]
    (hW : weakEquivalences (Over B) = contravariantHEquivalences B)
    (hF : fibrations (Over B) = contravariantHFibrations B)
    (hWo : weakEquivalences (Over B.op) = covariantHEquivalences B.op)
    (hFo : fibrations (Over B.op) = covariantHFibrations B.op)
    (h : IsHomotopyPullback sq) :
    IsHomotopyPullback (sq.map (overOpFunctor B)) := by
  let E := overOpFunctor B
  let : E.IsEquivalence := (overOpEquivalence B).isEquivalence_functor
  have weak {V V' : Over B} (t : V ⟶ V') (ht : WeakEquivalence t) :
      WeakEquivalence (E.map t) :=
    (weakEquivalence_iff _).2
      (hWo.symm ▸ (contravariantHEquivalences_iff t).1 (hW ▸ (weakEquivalence_iff _).1 ht))
  have fib {V V' : Over B} (t : V ⟶ V') (ht : Fibration t) : Fibration (E.map t) :=
    (fibration_iff _).2
      (hFo.symm ▸ (contravariantHFibrations_iff t).1 (hF ▸ (fibration_iff _).1 ht))
  let R := FibrantCospanResolution.ofCospan l r
  let : IsFibrant R.base := R.fibrant_base
  have ht : IsTerminal (E.obj (⊤_ (Over B))) :=
    terminalIsTerminal.isTerminalObj E
  have hbase : IsFibrant (E.obj R.base) :=
    (isFibrant_iff_of_isTerminal (E.map (terminal.from R.base)) ht).2
      (fib (terminal.from R.base) inferInstance)
  let S : FibrantCospanResolution (E.map l) (E.map r) :=
    { base := E.obj R.base
      left := E.obj R.left
      right := E.obj R.right
      f := E.map R.f
      g := E.map R.g
      k := E.map R.k
      i := E.map R.i
      j := E.map R.j
      i_f := by rw [← E.map_comp, R.i_f, E.map_comp]
      j_g := by rw [← E.map_comp, R.j_g, E.map_comp]
      fibrant_base := hbase
      fibration_f := fib R.f R.fibration_f
      fibration_g := fib R.g R.fibration_g
      weakEquivalence_k := weak R.k R.weakEquivalence_k
      weakEquivalence_i := weak R.i R.weakEquivalence_i
      weakEquivalence_j := weak R.j R.weakEquivalence_j }
  let P := (IsPullback.of_hasPullback R.f R.g).map E
  have hcmp : S.comparison (sq.map E) = E.map (R.comparison sq) ≫ P.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [S.comparison_fst, Category.assoc, P.isoPullback_hom_fst]
      change E.map a ≫ E.map R.i = E.map (R.comparison sq) ≫ E.map (pullback.fst R.f R.g)
      rw [← E.map_comp, ← E.map_comp, R.comparison_fst]
    · rw [S.comparison_snd, Category.assoc, P.isoPullback_hom_snd]
      change E.map b ≫ E.map R.j = E.map (R.comparison sq) ≫ E.map (pullback.snd R.f R.g)
      rw [← E.map_comp, ← E.map_comp, R.comparison_snd]
  apply (isHomotopyPullback_iff _ S).2
  change WeakEquivalence (S.comparison (sq.map E))
  rw [hcmp]
  let : WeakEquivalence (E.map (R.comparison sq)) :=
    weak _ ((isHomotopyPullback_iff sq R).1 h)
  infer_instance

/-- On the opposite parameter base, the shape gluing supplies an actual
covariant homotopy limit of the original cospan. -/
theorem isCovariantHomotopyLimit_op_relativeDiagramCores_of_isPushout
    (hp : IsCartesianFibration p) (h : IsPushout f g i j) [Mono f] :
    let D := relativeDiagramCores hp ⋙ overOpFunctor B
    let sq : CommSq (D.map i.op) (D.map j.op) (D.map f.op) (D.map g.op) :=
      (isPullback_relativeDiagramCores_over_of_isPushout hp h).toCommSq.map (overOpFunctor B)
    let e : WalkingCospan ≌ AsSmall.{u} WalkingCospan := AsSmall.equiv
    let c : Cone (cospan (D.map f.op) (D.map g.op)) :=
      PullbackCone.mk (D.map i.op) (D.map j.op) sq.w
    IsCovariantHomotopyLimit (c.whisker e.inverse) := by
  let D := relativeDiagramCores hp ⋙ overOpFunctor B
  let sq : CommSq (D.map i.op) (D.map j.op) (D.map f.op) (D.map g.op) :=
    (isPullback_relativeDiagramCores_over_of_isPushout hp h).toCommSq.map (overOpFunctor B)
  let e : WalkingCospan ≌ AsSmall.{u} WalkingCospan := AsSmall.equiv
  obtain ⟨M, _, hW, hF⟩ := exists_contravariantModelCategory B
  let := M
  obtain ⟨M', _, _, hCo, hWo, hFo, _, _⟩ := exists_covariantModelCategory B.op
  let := M'
  have hs : IsHomotopyPullback sq := isHomotopyPullback_map_overOp _ hW hF hWo hFo
    (isHomotopyPullback_relativeDiagramCores_of_isPushout hp h hW hF)
  let c : Cone (cospan (D.map f.op) (D.map g.op)) :=
    PullbackCone.mk (D.map i.op) (D.map j.op) sq.w
  exact (isCovariantHomotopyLimit_iff_isHomotopyLimit hCo hWo (c.whisker e.inverse)).2
    ((isHomotopyLimit_cospan_of_isHomotopyPullback sq hs).whiskerEquivalence e.symm)

/-- A left fibration on the opposite parameter base has a literal Yoneda
representative when its lifted family agrees with a printed Yoneda pullback. -/
def HasPrintedYonedaRepresentative {Y : SSet.{u}} (P : Over Y.op) : Prop :=
  ∃ x : Y _⦋0⦌,
    LeftFibrationCovariantZigzag
      (Over.mk ((SSet.uliftFunctor.{u + 1, u}).map P.hom))
      (Over.mk (pullback.snd pointedSpacesProjection (printedYonedaPresheaf x)))

/-- A printed Yoneda representative is witnessed by a vertex of the original
base and a covariant zigzag from the lifted family to its Yoneda pullback. -/
theorem hasPrintedYonedaRepresentative_iff {Y : SSet.{u}} (P : Over Y.op) :
    HasPrintedYonedaRepresentative P ↔
      ∃ x : Y _⦋0⦌,
        LeftFibrationCovariantZigzag
          (Over.mk ((SSet.uliftFunctor.{u + 1, u}).map P.hom))
          (Over.mk (pullback.snd pointedSpacesProjection (printedYonedaPresheaf x))) :=
  Iff.rfl

set_option backward.isDefEq.respectTransparency false in
private theorem hasPrintedYonedaRepresentative_iff_of_comparison {Y : SSet.{u}}
    (P : Over Y.op) (v : (printedPresheaves Y) _⦋0⦌)
    (h : LeftFibrationCovariantZigzag
      (Over.mk ((SSet.uliftFunctor.{u + 1, u}).map P.hom))
      (Over.mk (pullback.snd pointedSpacesProjection
        ((functionSpaceVertexEquiv _ spaces.{u}).symm v)))) :
    HasPrintedYonedaRepresentative P ↔
      essentialImageProperty (printedYonedaEmbedding Y) (HomotopyCategory.mk v) := by
  let f := (functionSpaceVertexEquiv _ spaces.{u}).symm v
  constructor
  · rintro ⟨x, hx⟩
    have hh : AreHomotopic (printedYonedaPresheaf x) f :=
      areHomotopic_of_leftFibrationCovariantZigzag (Relation.EqvGen.trans _ _ _ hx.symm h)
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      ← printedYonedaPresheaf_asVertex, Equiv.apply_symm_apply] at hh
    exact ⟨HomotopyCategory.mk (ULift.up x), hh⟩
  · rintro ⟨a, ha⟩
    let x := (HomotopyCategory.objEquiv a).down
    have hx : HomotopyCategory.mk (ULift.up x) = a :=
      HomotopyCategory.objEquiv.symm_apply_apply a
    have hh : AreHomotopic (printedYonedaPresheaf x) f := by
      rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        ← printedYonedaPresheaf_asVertex, Equiv.apply_symm_apply]
      change Nonempty ((mapHomotopyCategory (printedYonedaEmbedding Y)).obj
          (HomotopyCategory.mk (ULift.up x)) ≅ HomotopyCategory.mk v)
      rw [hx]
      exact ha
    exact ⟨x, Relation.EqvGen.trans _ _ _ h (pointedSpacesPullback_zigzag_of_areHomotopic hh.symm)⟩

/-- A finite covariant homotopy limit of represented left fibrations on the
opposite base is represented. The test runs on the actual supplied cone,
with the comparison into a single coherent classifying cone. -/
theorem hasPrintedYonedaRepresentative_of_isCovariantHomotopyLimit
    {Y : SSet.{u}} [Y.Quasicategory] (hY : AdmitsFiniteColimits Y.op)
    {J : Type u} [SmallCategory J] [((SSet.uliftFunctor.{u + 1, u}).obj (nerve J)).Finite]
    {F : J ⥤ Over Y.op} {c : Cone F} (hc : IsCovariantHomotopyLimit c)
    (hV : ∀ j, leftFibrations (F.obj j).hom) (hA : leftFibrations c.pt.hom)
    (hRep : ∀ j, HasPrintedYonedaRepresentative (F.obj j)) :
    HasPrintedYonedaRepresentative c.pt := by
  obtain ⟨G, _, _, _, hQ, hBase, hApex⟩ :=
    exists_classifyingCone_of_isCovariantHomotopyLimit hc hV hA
  let ι : J ⥤ WithInitial J := WithInitial.incl
  let Φ := ι.ran.obj G
  let q := relativeNerveClassifiedCone (ι := ι) WithInitial.starInitial Φ
  let U := SSet.uliftFunctor.{u + 1, u}
  have hB (k : (U.obj (nerve J)) _⦋0⦌) : essentialImageProperty (printedYonedaEmbedding Y)
      (HomotopyCategory.mk ((simplicialLeftConeDiagram.app _ ≫ q).app (op ⦋0⦌) k)) := by
    obtain ⟨k, rfl⟩ : ∃ k' : (nerve J) _⦋0⦌, ULift.up k' = k := ⟨k.down, rfl⟩
    obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
    apply (hasPrintedYonedaRepresentative_iff_of_comparison (F.obj j) _ ?_).1 (hRep j)
    rw [relativeNerveClassifiedCone_base WithInitial.starInitial Φ j]
    exact hBase j
  let : (U.obj Y).Quasicategory := (quasicategory_ulift_iff Y).2 inferInstance
  let : (printedPresheaves Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  have H := isStableUnderFiniteLimits_essentialImageProperty
    (admitsFiniteColimits_op_ulift hY) (isLeftExact_printedYonedaEmbedding hY)
    (printedYonedaEmbedding_isFullyFaithful Y)
  apply (hasPrintedYonedaRepresentative_iff_of_comparison c.pt _ ?_).2 (H q hQ hB)
  rw [relativeNerveClassifiedCone_apex WithInitial.starInitial Φ]
  exact hApex

private theorem finite_ulift_walkCospan :
    ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (AsSmall.{u} WalkingCospan))).Finite := by
  let T := nerve (AsSmall.{u} WalkingCospan)
  let : T.Finite := SimplicialObjectRestriction.finite_nerve_faceCospan
  refine ⟨Finite.of_surjective (α := T.N) (fun s ↦ SSet.N.mk (ULift.up s.simplex)
    ((nonDegenerate_ulift_iff T s.simplex).2 s.nonDegenerate)) fun t ↦ ?_⟩
  exact ⟨SSet.N.mk t.simplex.down ((nonDegenerate_ulift_iff T t.simplex.down).1 t.nonDegenerate),
    rfl⟩

/-- A shape pushout along a mono is represented by the pullback of its original
represented relative cores along their common represented restriction. -/
theorem hasPrintedYonedaRepresentative_relativeDiagramCore_of_isPushout
    (hB : AdmitsFiniteColimits B.op) (hp : IsCartesianFibration p) (h : IsPushout f g i j)
    [Mono f]
    (hK : HasPrintedYonedaRepresentative ((relativeDiagramCores hp ⋙ overOpFunctor B).obj (op K)))
    (hL : HasPrintedYonedaRepresentative ((relativeDiagramCores hp ⋙ overOpFunctor B).obj (op L)))
    (hM : HasPrintedYonedaRepresentative ((relativeDiagramCores hp ⋙ overOpFunctor B).obj (op M))) :
    HasPrintedYonedaRepresentative ((relativeDiagramCores hp ⋙ overOpFunctor B).obj (op N)) := by
  let D := relativeDiagramCores hp ⋙ overOpFunctor B
  let e : WalkingCospan ≌ AsSmall.{u} WalkingCospan := AsSmall.equiv
  let : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (AsSmall.{u} WalkingCospan))).Finite :=
    finite_ulift_walkCospan
  have hLeft (A : SSet.{u}) : leftFibrations (D.obj (op A)).hom :=
    (rightFibrations_iff_op_leftFibrations _).1
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_relativeDiagramCoreBase hp A))
  have hc := isCovariantHomotopyLimit_op_relativeDiagramCores_of_isPushout hp h
  refine hasPrintedYonedaRepresentative_of_isCovariantHomotopyLimit hB hc ?_ (hLeft N) ?_
  · intro x
    rcases h : e.inverse.obj x with (_ | _ | _)
    · change leftFibrations ((cospan (D.map f.op) (D.map g.op)).obj (e.inverse.obj x)).hom
      rw [h]
      exact hLeft K
    · change leftFibrations ((cospan (D.map f.op) (D.map g.op)).obj (e.inverse.obj x)).hom
      rw [h]
      exact hLeft L
    · change leftFibrations ((cospan (D.map f.op) (D.map g.op)).obj (e.inverse.obj x)).hom
      rw [h]
      exact hLeft M
  · intro x
    change HasPrintedYonedaRepresentative ((cospan (D.map f.op) (D.map g.op)).obj (e.inverse.obj x))
    rcases h : e.inverse.obj x with (_ | _ | _)
    · exact hK
    · exact hL
    · exact hM

omit [B.Quasicategory] in
/-- A section equivalence of right fibrations carries representability in either
direction, through their actual maps over the original base. -/
theorem hasPrintedYonedaRepresentative_iff_of_rightFibrationSectionEquivalence {P Q : Over B}
    (f : P ⟶ Q) (hP : rightFibrations P.hom) (hQ : rightFibrations Q.hom)
    (hf : RightFibrationSectionEquivalence f) :
    HasPrintedYonedaRepresentative ((overOpFunctor B).obj P) ↔
      HasPrintedYonedaRepresentative ((overOpFunctor B).obj Q) := by
  have he := ((rightFibrationPointwiseEquivalence_tfae f hP hQ).out 3 1).1 hf
  have hc := (contravariantHEquivalences_iff_rightFibrationPointwiseEquivalence f hP hQ).2 he
  have h := uliftZigzag_of_covariantComparison ((overOpFunctor B).map f)
    ((rightFibrations_iff_op_leftFibrations _).1 hP) ((rightFibrations_iff_op_leftFibrations _).1 hQ)
    ((contravariantHEquivalences_iff f).1 hc)
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, Relation.EqvGen.trans _ _ _ h.symm hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, Relation.EqvGen.trans _ _ _ h hx⟩⟩

private theorem rightFibrationSectionEquivalence_relativeDiagramCoreRestrict
    (hp : IsCartesianFibration p) (a : K ⟶ L) (ha : innerAnodyneExtensions a) :
    RightFibrationSectionEquivalence ((relativeDiagramCores hp).map a.op) := by
  let P := (relativeDiagramCores hp).obj (op L)
  let Q := (relativeDiagramCores hp).obj (op K)
  let f : P ⟶ Q := (relativeDiagramCores hp).map a.op
  have hP : rightFibrations P.hom :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_relativeDiagramCoreBase hp L)
  have hQ : rightFibrations Q.hom :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_relativeDiagramCoreBase hp K)
  apply ((rightFibrationPointwiseEquivalence_tfae f hP hQ).out 1 3).1
  intro b
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (pullback (relativeDiagramCoreBase p L) b).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hP b
  let : (pullback (relativeDiagramCoreBase p K) b).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hQ b
  change HasSimplicialHomotopyInverse (baseChangeMap (relativeDiagramCoreRestrict_base hp a) b)
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_relativeDiagramCoreRestrict hp ha b))

private theorem representedCoreRestrict_iff_of_innerAnodyne
    (hp : IsCartesianFibration p) (a : K ⟶ L) (ha : innerAnodyneExtensions a) :
    let D := relativeDiagramCores hp ⋙ overOpFunctor B
    HasPrintedYonedaRepresentative (D.obj (op L)) ↔
      HasPrintedYonedaRepresentative (D.obj (op K)) :=
  hasPrintedYonedaRepresentative_iff_of_rightFibrationSectionEquivalence
    ((relativeDiagramCores hp).map a.op)
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_relativeDiagramCoreBase hp L))
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_relativeDiagramCoreBase hp K))
    (rightFibrationSectionEquivalence_relativeDiagramCoreRestrict hp a ha)

/-- Starting with the represented degree-zero and degree-one cores, each
standard simplex degree of the actual compact comma is represented. The
induction uses the edge and tail restrictions along their actual common
vertex, followed by the inner-anodyne spine comparison. -/
theorem hasPrintedYonedaRepresentative_compactArrowCommaDegrees
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F : Y _⦋0⦌)
    (h₀ : HasPrintedYonedaRepresentative ((compactArrowCommaDegrees hY F ⋙ overOpFunctor Y).obj
      (op ⦋0⦌)))
    (h₁ : HasPrintedYonedaRepresentative ((compactArrowCommaDegrees hY F ⋙ overOpFunctor Y).obj
      (op ⦋1⦌))) (n : ℕ) :
    HasPrintedYonedaRepresentative ((compactArrowCommaDegrees hY F ⋙ overOpFunctor Y).obj
      (op ⦋n⦌)) := by
  let hp := isCartesianFibration_compactArrowPointCommaBase hY F
  let D := relativeDiagramCores hp ⋙ overOpFunctor Y
  have hspine (n : ℕ) : HasPrintedYonedaRepresentative
      (D.obj (op (necklaceSubcomplex.{u + 1} (List.replicate n 1) : SSet.{u + 1}))) := by
    induction n with
    | zero =>
      exact (representedCoreRestrict_iff_of_innerAnodyne hp (necklaceSubcomplex []).ι
        (innerAnodyneExtensions_necklaceSubcomplex_ι [])).1 h₀
    | succ n ih =>
      let a : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] :=
        SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))
      let : Mono a := stdSimplex.isTerminalObj₀.mono_from a
      exact hasPrintedYonedaRepresentative_relativeDiagramCore_of_isPushout
        hY.admitsFiniteColimits_op hp (isPushout_necklaceSubcomplex_cons 1 (List.replicate n 1)) h₀ h₁ ih
  let L := List.replicate n 1
  have hn : HasPrintedYonedaRepresentative (D.obj (op (Δ[L.sum] : SSet.{u + 1}))) :=
    (representedCoreRestrict_iff_of_innerAnodyne hp (necklaceSubcomplex L).ι
      (innerAnodyneExtensions_necklaceSubcomplex_ι L)).2 (hspine n)
  change HasPrintedYonedaRepresentative (D.obj (op (Δ[n] : SSet.{u + 1})))
  simpa [L] using hn

end

end HigherToposTheory
