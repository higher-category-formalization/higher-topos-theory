module

public import HigherToposTheory.Chapter1.HomotopyPushout
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter2.HomotopyCartesianSquares
public import HigherToposTheory.Chapter2.SimplicialSliceBaseChange
public import HigherToposTheory.Chapter6.KanArrowRelativeMinimal
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter2.OrdinaryAnodyneProducts
import Mathlib.CategoryTheory.Adhesive.Basic
import LeanFormalizations.Quasicategories.LeftFibrationHornAttachment
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.AlgebraicTopology.ModelCategory.Over
import Mathlib.CategoryTheory.Limits.Comma

/-!
# Gluing homotopy Cartesian morphisms of simplicial arrows

[HTT Lemma 6.1.3.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=567).
The Kan–Quillen gap test here uses geometric weak equivalences, so the
simplicial sets in the original pushout need not be Kan complexes.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

private theorem simplicialSet_cofibrant (X : SSet.{u}) : IsCofibrant X :=
  (isCofibrant_iff_of_isInitial (initial.to X) initialIsInitial).2
    ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)

private abbrev ArrowReplacement (Q : Arrow SSet.{u}) :=
  MorphismProperty.MapFactorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) Q.hom

def arrowGap {P Q : Arrow SSet.{u}} (f : P ⟶ Q) {Z : SSet.{u}}
    {z : Z ⟶ Q.right} (a : Q.left ⟶ Z) (ha : a ≫ z = Q.hom) :
    P.left ⟶ pullback z f.right :=
  pullback.lift (f.left ≫ a) P.hom (by rw [Category.assoc, ha, Arrow.w])

@[reassoc (attr := simp)]
theorem arrowGap_fst {P Q : Arrow SSet.{u}} (f : P ⟶ Q) {Z : SSet.{u}}
    {z : Z ⟶ Q.right} (a : Q.left ⟶ Z) (ha : a ≫ z = Q.hom) :
    arrowGap f a ha ≫ pullback.fst z f.right = f.left ≫ a := by
  simp [arrowGap]

@[reassoc (attr := simp)]
theorem arrowGap_snd {P Q : Arrow SSet.{u}} (f : P ⟶ Q) {Z : SSet.{u}}
    {z : Z ⟶ Q.right} (a : Q.left ⟶ Z) (ha : a ≫ z = Q.hom) :
    arrowGap f a ha ≫ pullback.snd z f.right = P.hom := by
  simp [arrowGap]

/-- Homotopy Cartesian for the Kan–Quillen model on arbitrary simplicial sets.
Replace the target vertical map by a Kan fibration over its original base. -/
def IsKanHomotopyCartesian {P Q : Arrow SSet.{u}} (f : P ⟶ Q) : Prop :=
  ∀ R : ArrowReplacement Q, WeakEquivalence (arrowGap f R.i R.fac)

private theorem pullback_trivialFibration {S T : SSet.{u}} (g : T ⟶ S)
    {X Y : Over S} (f : X ⟶ Y) (hf : trivialFibrations (Over S) f) :
    trivialFibrations (Over T) ((Over.pullback g).map f) := by
  rw [← cofibrations_rlp] at hf ⊢
  intro A B i hi
  apply ((Over.mapPullbackAdj g).hasLiftingProperty_iff i f).1
  apply hf
  exact (cofibration_iff _).1 ((cofibrations_over_iff _ _).2
    ((cofibrations_over_iff _ _).1 ((cofibration_iff _).2 hi)))

private theorem pullback_weakEquivalence_of_fibrant {S T : SSet.{u}} (g : T ⟶ S)
    {X Y : Over S} [IsFibrant X] [IsFibrant Y] (f : X ⟶ Y) [WeakEquivalence f] :
    WeakEquivalence ((Over.pullback g).map f) := by
  let F := Over.pullback g
  let R := Classical.choice (inferInstance : Nonempty (FibrantBrownFactorization f))
  have hp : trivialFibrations (Over S) R.p :=
    (mem_trivialFibrations_iff _).2 ⟨(fibration_iff _).2 R.hp, inferInstance⟩
  have hr : trivialFibrations (Over S) R.r := mem_trivialFibrations _
  have : WeakEquivalence (F.map R.p) :=
    ((mem_trivialFibrations_iff _).1 (pullback_trivialFibration g _ hp)).2
  have : WeakEquivalence (F.map R.r) :=
    ((mem_trivialFibrations_iff _).1 (pullback_trivialFibration g _ hr)).2
  have : WeakEquivalence (F.map R.i) := weakEquivalence_of_postcomp_of_fac (by
    rw [← F.map_comp, R.i_r, F.map_id] : F.map R.i ≫ F.map R.r = 𝟙 _)
  rw [← R.fac, F.map_comp]
  infer_instance

private theorem over_fibrant {X S : SSet.{u}} (p : X ⟶ S) [Fibration p] :
    IsFibrant (Over.mk p) := by
  let q : Over.mk p ⟶ Over.mk (𝟙 S) := Over.homMk p (Category.comp_id _)
  apply (isFibrant_iff_of_isTerminal q Over.mkIdTerminal).2
  exact (fibrations_over_iff S q).2 (show Fibration p from inferInstance)

private theorem arrowGap_iff_of_replacement {P Q : Arrow SSet.{u}} (f : P ⟶ Q)
    {Z : SSet.{u}} {z : Z ⟶ Q.right} [Fibration z] (a : Q.left ⟶ Z) [WeakEquivalence a]
    (ha : a ≫ z = Q.hom) (R : ArrowReplacement Q) :
    WeakEquivalence (arrowGap f R.i R.fac) ↔ WeakEquivalence (arrowGap f a ha) := by
  let : Cofibration R.i := (cofibration_iff _).2 R.hi.1
  let : WeakEquivalence R.i := (weakEquivalence_iff _).2 R.hi.2
  let : Fibration R.p := (fibration_iff _).2 R.hp
  let sq : CommSq a R.i z R.p := ⟨ha.trans R.fac.symm⟩
  let l : Over.mk R.p ⟶ Over.mk z := Over.homMk sq.lift sq.fac_right
  let : WeakEquivalence sq.lift := weakEquivalence_of_precomp_of_fac sq.fac_left
  let : WeakEquivalence l := (weakEquivalences_over_iff _ _).2 ‹WeakEquivalence sq.lift›
  let : IsFibrant (Over.mk R.p) := over_fibrant _
  let : IsFibrant (Over.mk z) := over_fibrant _
  let m := ((Over.pullback f.right).map l).left
  let : WeakEquivalence ((Over.pullback f.right).map l) :=
    pullback_weakEquivalence_of_fibrant f.right l
  let : WeakEquivalence m :=
    (weakEquivalences_over_iff _ _).1 ‹WeakEquivalence ((Over.pullback f.right).map l)›
  have heq : arrowGap f R.i R.fac ≫ m = arrowGap f a ha := by
    apply pullback.hom_ext
    · simp [m, l, arrowGap, sq.fac_left]
    · simp [m, l, arrowGap]
  rw [← heq]
  exact (weakEquivalence_postcomp_iff _ _).symm

/-- The geometric gap condition can be checked with any weak equivalence to
a Kan fibration over the same original target base. -/
theorem isKanHomotopyCartesian_iff_gap {P Q : Arrow SSet.{u}} (f : P ⟶ Q)
    {Z : SSet.{u}} {z : Z ⟶ Q.right} [Fibration z] (a : Q.left ⟶ Z) [WeakEquivalence a]
    (ha : a ≫ z = Q.hom) :
    IsKanHomotopyCartesian f ↔ WeakEquivalence (arrowGap f a ha) :=
  ⟨fun h ↦ (arrowGap_iff_of_replacement f a ha
    (MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _) Q.hom)).1 (h _),
   fun h R ↦ (arrowGap_iff_of_replacement f a ha R).2 h⟩

/-- On Kan corners, the geometric gap test agrees with the Book's
homotopy-inverse test for the very same square and gap map. -/
theorem isKanHomotopyCartesian_iff_isHomotopyCartesian {P Q : Arrow SSet.{u}}
    [P.left.KanComplex] [P.right.KanComplex] [Q.left.KanComplex] [Q.right.KanComplex]
    (f : P ⟶ Q) :
    IsKanHomotopyCartesian f ↔ IsHomotopyCartesian f.left P.hom Q.hom f.right := by
  let sq : CommSq f.left P.hom Q.hom f.right := ⟨Arrow.w f⟩
  obtain ⟨R⟩ := KanFibrationReplacement.nonempty Q.hom
  let : WeakEquivalence R.i := (weakEquivalence_iff _).2
    (simplicialGeometricWeakEquivalences_of_homotopyInverse R.hasSimplicialHomotopyInverse)
  let : Fibration (pullback.snd R.p f.right) := inferInstance
  let : (pullback R.p f.right).KanComplex := isFibrant_of_fibration (pullback.snd R.p f.right)
  have he : arrowGap f R.i R.fac = R.gap sq := by
    apply pullback.hom_ext <;> simp
  rw [isKanHomotopyCartesian_iff_gap f R.i R.fac, he, weakEquivalence_iff]
  change simplicialGeometricWeakEquivalences (R.gap sq) ↔ _
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan]
  exact ⟨fun h ↦ (isHomotopyCartesian_iff_exists sq).2 ⟨R, h⟩,
    fun h ↦ h.hasSimplicialHomotopyInverse_gap R⟩

private theorem weakEquivalence_pushout_comparison
    {A B C D A' B' C' D' : SSet.{u}}
    {i : A ⟶ B} {j : A ⟶ C} {k : B ⟶ D} {l : C ⟶ D}
    {i' : A' ⟶ B'} {j' : A' ⟶ C'} {k' : B' ⟶ D'} {l' : C' ⟶ D'}
    (h : IsPushout i j k l) (h' : IsPushout i' j' k' l')
    [Mono j] [Mono j']
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') (d : D ⟶ D')
    [WeakEquivalence a] [WeakEquivalence b] [WeakEquivalence c]
    (hi : i ≫ b = a ≫ i') (hj : j ≫ c = a ≫ j')
    (hk : k ≫ d = b ≫ k') (hl : l ≫ d = c ≫ l') : WeakEquivalence d := by
  let : Cofibration j := (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
  let : Cofibration j' := (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
  let R := CofibrantSpanResolution.ofSpan i j
  let : WeakEquivalence R.π := R.weakEquivalence_π
  let : WeakEquivalence R.π₀ := R.weakEquivalence_π₀
  let : WeakEquivalence R.π₁ := R.weakEquivalence_π₁
  let R' : CofibrantSpanResolution i' j' :=
    { apex := R.apex, left := R.left, right := R.right, i := R.i, j := R.j
      π := R.π ≫ a, π₀ := R.π₀ ≫ b, π₁ := R.π₁ ≫ c
      i_π₀ := by rw [← Category.assoc, R.i_π₀, Category.assoc, hi, Category.assoc]
      j_π₁ := by rw [← Category.assoc, R.j_π₁, Category.assoc, hj, Category.assoc]
      cofibrant_apex := R.cofibrant_apex
      cofibration_i := R.cofibration_i
      cofibration_j := R.cofibration_j
      weakEquivalence_π := inferInstance
      weakEquivalence_π₀ := inferInstance
      weakEquivalence_π₁ := inferInstance }
  let : WeakEquivalence (R.comparison h.toCommSq) :=
    (isHomotopyPushout_iff h.toCommSq R).1
      (isHomotopyPushout_of_isPushout h (.inl ⟨simplicialSet_cofibrant _, simplicialSet_cofibrant _⟩))
  have hh : R.comparison h.toCommSq ≫ d = R'.comparison h'.toCommSq := by
    apply pushout.hom_ext
    · rw [CofibrantSpanResolution.inl_comparison_assoc, hk]
      simpa only [R', Category.assoc] using (CofibrantSpanResolution.inl_comparison R' h'.toCommSq).symm
    · rw [CofibrantSpanResolution.inr_comparison_assoc, hl]
      simpa only [R', Category.assoc] using (CofibrantSpanResolution.inr_comparison R' h'.toCommSq).symm
  let : WeakEquivalence (R'.comparison h'.toCommSq) :=
    (isHomotopyPushout_iff h'.toCommSq R').1 (isHomotopyPushout_of_isPushout h'
      (.inl ⟨simplicialSet_cofibrant _, simplicialSet_cofibrant _⟩))
  exact weakEquivalence_of_precomp_of_fac hh

private theorem weakEquivalence_arrowGap_comp {P Q T : Arrow SSet.{u}}
    (p : P ⟶ Q) (g : Q ⟶ T) (hp : IsKanHomotopyCartesian p) (hg : IsKanHomotopyCartesian g)
    (F : ArrowReplacement T) : WeakEquivalence (arrowGap (p ≫ g) F.i F.fac) := by
  let : Fibration F.p := (fibration_iff _).2 F.hp
  let : Fibration (pullback.snd F.p g.right) := inferInstance
  let : WeakEquivalence (arrowGap g F.i F.fac) := hg F
  have hw : arrowGap g F.i F.fac ≫ pullback.snd F.p g.right = Q.hom := by
    simp [arrowGap]
  let e := pullbackLeftPullbackSndIso F.p g.right p.right
  let : WeakEquivalence (arrowGap p (arrowGap g F.i F.fac) hw) :=
    (isKanHomotopyCartesian_iff_gap p _ hw).1 hp
  have he : arrowGap p (arrowGap g F.i F.fac) hw ≫ e.hom =
      arrowGap (p ≫ g) F.i F.fac := by
    apply pullback.hom_ext
    · calc
        _ = (p.left ≫ g.left) ≫ F.i := by simp [e, Category.assoc]
        _ = _ := (arrowGap_fst (p ≫ g) F.i F.fac).symm
    · calc
        _ = P.hom := by simp [e, Category.assoc]
        _ = _ := (arrowGap_snd (p ≫ g) F.i F.fac).symm
  have h : WeakEquivalence (arrowGap p (arrowGap g F.i F.fac) hw ≫ e.hom) := inferInstance
  exact he ▸ h

private theorem pullback_over_map_isPullback {S T : SSet.{u}} (g : T ⟶ S)
    {A B : Over S} (f : A ⟶ B) :
    IsPullback ((Over.pullback g).map f).left (pullback.fst A.hom g)
      (pullback.fst B.hom g) f.left := by
  apply IsPullback.of_right (h₁₂ := pullback.snd B.hom g) (v₁₃ := g) (h₂₂ := B.hom)
  · simpa only [Over.pullback_map_left, pullback.lift_snd, Over.w] using
      (IsPullback.of_hasPullback A.hom g).flip
  · simp only [Over.pullback_map_left, pullback.lift_fst]
  · exact (IsPullback.of_hasPullback B.hom g).flip

private def arrowGapOver {P T : Arrow SSet.{u}} (r : P ⟶ T) (F : ArrowReplacement T) :
    P.left ⟶ ((Over.pullback F.p).obj (Over.mk r.right)).left :=
  arrowGap r F.i F.fac ≫ (pullbackSymmetry F.p r.right).hom

@[reassoc (attr := simp)]
private theorem arrowGapOver_fst {P T : Arrow SSet.{u}} (r : P ⟶ T)
    (F : ArrowReplacement T) :
    arrowGapOver r F ≫ pullback.fst r.right F.p = P.hom := by
  simp [arrowGapOver]

@[reassoc (attr := simp)]
private theorem arrowGapOver_snd {P T : Arrow SSet.{u}} (r : P ⟶ T)
    (F : ArrowReplacement T) :
    arrowGapOver r F ≫ pullback.snd r.right F.p = r.left ≫ F.i := by
  simp [arrowGapOver]

private theorem arrowGapOver_naturality {P Q T : Arrow SSet.{u}}
    (p : P ⟶ Q) (g : Q ⟶ T) (F : ArrowReplacement T) :
    p.left ≫ arrowGapOver g F =
      arrowGapOver (p ≫ g) F ≫ ((Over.pullback F.p).map
        (Over.homMk p.right rfl : Over.mk (p ≫ g).right ⟶ Over.mk g.right)).left := by
  let t : Over.mk (p ≫ g).right ⟶ Over.mk g.right := Over.homMk p.right rfl
  let m := ((Over.pullback F.p).map t).left
  have ha : m ≫ pullback.fst g.right F.p =
      pullback.fst (p ≫ g).right F.p ≫ p.right :=
    (pullback_over_map_isPullback F.p t).w
  have hb : m ≫ pullback.snd g.right F.p = pullback.snd (p ≫ g).right F.p :=
    Over.w ((Over.pullback F.p).map t)
  change p.left ≫ arrowGapOver g F = arrowGapOver (p ≫ g) F ≫ m
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ pullback.fst g.right F.p = (_ ≫ _) ≫ pullback.fst g.right F.p
    rw [Category.assoc, arrowGapOver_fst, Arrow.w, Category.assoc, ha, arrowGapOver_fst_assoc]
  · change (_ ≫ _) ≫ pullback.snd g.right F.p = (_ ≫ _) ≫ pullback.snd g.right F.p
    rw [Category.assoc, arrowGapOver_snd, Category.assoc, hb, arrowGapOver_snd]
    rfl

private theorem arrowGapOver_naturality_of_eq {P Q T : Arrow SSet.{u}}
    (p : P ⟶ Q) (g : Q ⟶ T) (r : P ⟶ T) (F : ArrowReplacement T)
    (hw : r = p ≫ g) :
    p.left ≫ arrowGapOver g F =
      arrowGapOver r F ≫ ((Over.pullback F.p).map (Over.homMk p.right
        (congrArg Arrow.Hom.right hw.symm) : Over.mk r.right ⟶ Over.mk g.right)).left := by
  subst r
  exact arrowGapOver_naturality p g F

/-- The second conclusion of HTT Lemma 6.1.3.12. The comparisons on the given
pushout legs glue to the comparison at its actual apex. -/
theorem isKanHomotopyCartesian_of_pushout_inclusions
    {P Q R M T : Arrow SSet.{u}} {p : P ⟶ Q} {q : P ⟶ R}
    {i : Q ⟶ M} {j : R ⟶ M} (sq : IsPushout p q i j)
    [Mono q.left] [Mono q.right] (hp : IsKanHomotopyCartesian p) (r : M ⟶ T)
    (hi : IsKanHomotopyCartesian (i ≫ r)) (hj : IsKanHomotopyCartesian (j ≫ r)) :
    IsKanHomotopyCartesian r := by
  intro F
  have hw : p ≫ i ≫ r = q ≫ j ≫ r := by
    rw [← Category.assoc, sq.w, Category.assoc]
  let a := Over.mk (p ≫ i ≫ r).right
  let b := Over.mk (i ≫ r).right
  let c := Over.mk (j ≫ r).right
  let d := Over.mk r.right
  let p' : a ⟶ b := Over.homMk p.right rfl
  let q' : a ⟶ c := Over.homMk q.right (congrArg Arrow.Hom.right hw.symm)
  let i' : b ⟶ d := Over.homMk i.right rfl
  let j' : c ⟶ d := Over.homMk j.right rfl
  let : Mono q'.left := ‹Mono q.right›
  let W := Over.pullback F.p
  have hs : IsPushout q'.left p'.left j'.left i'.left := (sq.map Arrow.rightFunc).flip
  have hs' := SimplicialSliceBaseChange.isPushout_pullback_map_of_mono F.p hs
  let : Mono (W.map q').left := (pullback_over_map_isPullback F.p q').mono_fst_of_mono
  let : WeakEquivalence (arrowGap (p ≫ i ≫ r) F.i F.fac) :=
    weakEquivalence_arrowGap_comp p (i ≫ r) hp hi F
  let : WeakEquivalence (arrowGap (i ≫ r) F.i F.fac) := hi F
  let : WeakEquivalence (arrowGap (j ≫ r) F.i F.fac) := hj F
  let : WeakEquivalence (arrowGapOver (p ≫ i ≫ r) F) := by
    unfold arrowGapOver
    infer_instance
  let : WeakEquivalence (arrowGapOver (i ≫ r) F) := by
    unfold arrowGapOver
    infer_instance
  let : WeakEquivalence (arrowGapOver (j ≫ r) F) := by
    unfold arrowGapOver
    infer_instance
  have hq : q.left ≫ arrowGapOver (j ≫ r) F =
      arrowGapOver (p ≫ i ≫ r) F ≫ (W.map q').left := by
    exact arrowGapOver_naturality_of_eq q (j ≫ r) (p ≫ i ≫ r) F hw
  have htop : IsPushout p.left q.left i.left j.left := sq.map Arrow.leftFunc
  let : WeakEquivalence (arrowGapOver r F) :=
    weakEquivalence_pushout_comparison htop hs'.flip
      (arrowGapOver (p ≫ i ≫ r) F) (arrowGapOver (i ≫ r) F)
      (arrowGapOver (j ≫ r) F) (arrowGapOver r F)
      (arrowGapOver_naturality p (i ≫ r) F) hq
      (arrowGapOver_naturality i r F) (arrowGapOver_naturality j r F)
  exact (weakEquivalence_postcomp_iff _ (pullbackSymmetry F.p r.right).hom).1
    ‹WeakEquivalence (arrowGapOver r F)›

private theorem isKanHomotopyCartesian_iff_change_totals
    {X Y X' Y' S T : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ T}
    {p' : X' ⟶ S} {q' : Y' ⟶ T} {u : S ⟶ T}
    {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (hf : f ≫ q = p ≫ u) (hf' : f' ≫ q' = p' ≫ u)
    (a : X ⟶ X') (b : Y ⟶ Y') [WeakEquivalence a] [WeakEquivalence b]
    (ha : a ≫ p' = p) (hb : b ≫ q' = q) (h : f ≫ b = a ≫ f') :
    IsKanHomotopyCartesian (Arrow.homMk f u hf : Arrow.mk p ⟶ Arrow.mk q) ↔
      IsKanHomotopyCartesian (Arrow.homMk f' u hf' : Arrow.mk p' ⟶ Arrow.mk q') := by
  let B : ArrowReplacement (Arrow.mk q') :=
    MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _) q'
  let : Fibration B.p := (fibration_iff _).2 B.hp
  let : WeakEquivalence B.i := (weakEquivalence_iff _).2 B.hi.2
  let : WeakEquivalence (b ≫ B.i) := inferInstance
  let E : Arrow.mk p ⟶ Arrow.mk q := Arrow.homMk f u hf
  let E' : Arrow.mk p' ⟶ Arrow.mk q' := Arrow.homMk f' u hf'
  have hB : (b ≫ B.i) ≫ B.p = q := by
    rw [Category.assoc, B.fac]
    exact hb
  change IsKanHomotopyCartesian E ↔ IsKanHomotopyCartesian E'
  rw [isKanHomotopyCartesian_iff_gap E (b ≫ B.i) hB,
    isKanHomotopyCartesian_iff_gap E' B.i B.fac]
  have hw : arrowGap E (b ≫ B.i) hB = a ≫ arrowGap E' B.i B.fac := by
    apply pullback.hom_ext
    · have hh : arrowGap E' B.i B.fac ≫ pullback.fst B.p E.right = f' ≫ B.i :=
        arrowGap_fst E' B.i B.fac
      rw [arrowGap_fst, Category.assoc, hh]
      change f ≫ b ≫ B.i = a ≫ f' ≫ B.i
      rw [← Category.assoc, h, Category.assoc]
    · have hh : arrowGap E' B.i B.fac ≫ pullback.snd B.p E.right = p' :=
        arrowGap_snd E' B.i B.fac
      rw [arrowGap_snd, Category.assoc, hh]
      exact ha.symm
  rw [hw, weakEquivalence_precomp_iff]

private theorem isPullback_of_isKanHomotopyCartesian_minimal
    {P Q : Arrow SSet.{u}} (p : P ⟶ Q)
    (hP : IsMinimalKanFibration P.hom) (hQ : IsMinimalKanFibration Q.hom)
    (h : IsKanHomotopyCartesian p) : IsPullback p.left P.hom Q.hom p.right := by
  let : Fibration Q.hom := hQ.1
  have h₀ : (𝟙 Q.left) ≫ Q.hom = Q.hom := by simp
  let a := arrowGap p (𝟙 Q.left) h₀
  let : WeakEquivalence a := (isKanHomotopyCartesian_iff_gap p _ h₀).1 h
  let : IsIso a := isIso_of_weakEquivalence_between_minimalKanFibrations hP
    (isMinimalKanFibration_pullback_snd hQ p.right) a (arrowGap_snd p _ h₀)
  exact IsPullback.of_iso_pullback ⟨Arrow.w p⟩ (asIso a)
    (by simp [a]) (by simp [a])

/-- An actual pullback of a Kan fibration is homotopy Cartesian over any base. -/
theorem isKanHomotopyCartesian_of_isPullback {P Q : Arrow SSet.{u}} (p : P ⟶ Q)
    [Fibration Q.hom] (h : IsPullback p.left P.hom Q.hom p.right) :
    IsKanHomotopyCartesian p := by
  have h₀ : (𝟙 Q.left) ≫ Q.hom = Q.hom := by simp
  have he : arrowGap p (𝟙 Q.left) h₀ = h.isoPullback.hom := by
    apply pullback.hom_ext <;> simp
  apply (isKanHomotopyCartesian_iff_gap p _ h₀).2
  rw [he]
  infer_instance

private theorem fibration_of_pushout_pullback_arms
    {A B C D E F G : SSet.{u}} {a : A ⟶ B} {b : A ⟶ C}
    {i : B ⟶ D} {j : C ⟶ D} (sq : IsPushout a b i j)
    {p : E ⟶ B} {q : F ⟶ C} {r : G ⟶ D}
    {e : E ⟶ G} {f : F ⟶ G} (he : IsPullback e p r i) (hf : IsPullback f q r j)
    [Fibration p] [Fibration q] : Fibration r := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  open LeanFormalizations.Quasicategories in
  have hp := (fibration_iff_isLeftFibration_and_isRightFibration p).1 inferInstance
  open LeanFormalizations.Quasicategories in
  have hq := (fibration_iff_isLeftFibration_and_isRightFibration q).1 inferInstance
  open LeanFormalizations.Quasicategories in
  refine (fibration_iff_isLeftFibration_and_isRightFibration r).2 ⟨?_, ?_⟩
  · exact (isLeftFibration_iff_leftFibrations _).2 (leftFibrations_of_isPushout_of_isPullback sq
      he hf ((isLeftFibration_iff_leftFibrations _).1 hp.1)
      ((isLeftFibration_iff_leftFibrations _).1 hq.1))
  · apply (isRightFibration_iff_op_isLeftFibration r).2
    exact (isLeftFibration_iff_leftFibrations _).2
      (leftFibrations_of_isPushout_of_isPullback (sq.map SSet.opFunctor)
      (he.map SSet.opFunctor) (hf.map SSet.opFunctor)
      ((isLeftFibration_iff_leftFibrations _).1 ((isRightFibration_iff_op_isLeftFibration p).1 hp.2))
      ((isLeftFibration_iff_leftFibrations _).1 ((isRightFibration_iff_op_isLeftFibration q).1 hq.2)))

private structure SimplicialSpanOver {S T U : SSet.{u}} (p : S ⟶ T) (q : S ⟶ U) where
  X : SSet.{u}
  Y : SSet.{u}
  Z : SSet.{u}
  x : X ⟶ S
  y : Y ⟶ T
  z : Z ⟶ U
  left : X ⟶ Y
  right : X ⟶ Z
  left_w : left ≫ y = x ≫ p
  right_w : right ≫ z = x ≫ q

namespace SimplicialSpanOver

variable {S T U D : SSet.{u}} {p : S ⟶ T} {q : S ⟶ U}
  {i : T ⟶ D} {j : U ⟶ D}

private def leftArrow (A : SimplicialSpanOver p q) : Arrow.mk A.x ⟶ Arrow.mk A.y :=
  Arrow.homMk A.left p A.left_w

private def rightArrow (A : SimplicialSpanOver p q) : Arrow.mk A.x ⟶ Arrow.mk A.z :=
  Arrow.homMk A.right q A.right_w

private def apex (A : SimplicialSpanOver p q) (w : p ≫ i = q ≫ j) :
    pushout A.left A.right ⟶ D :=
  pushout.desc (A.y ≫ i) (A.z ≫ j) (by
    rw [← Category.assoc, A.left_w, Category.assoc, w, ← Category.assoc,
      ← A.right_w, Category.assoc])

private def inl (A : SimplicialSpanOver p q) (w : p ≫ i = q ≫ j) :
    Arrow.mk A.y ⟶ Arrow.mk (A.apex w) :=
  Arrow.homMk (pushout.inl _ _) i (pushout.inl_desc _ _ _)

private def inr (A : SimplicialSpanOver p q) (w : p ≫ i = q ≫ j) :
    Arrow.mk A.z ⟶ Arrow.mk (A.apex w) :=
  Arrow.homMk (pushout.inr _ _) j (pushout.inr_desc _ _ _)

private structure Comparison (A B : SimplicialSpanOver p q) where
  a : A.X ⟶ B.X
  b : A.Y ⟶ B.Y
  c : A.Z ⟶ B.Z
  a_w : a ≫ B.x = A.x
  b_w : b ≫ B.y = A.y
  c_w : c ≫ B.z = A.z
  left_w : A.left ≫ b = a ≫ B.left
  right_w : A.right ≫ c = a ≫ B.right
  we_a : WeakEquivalence a
  we_b : WeakEquivalence b
  we_c : WeakEquivalence c

private theorem Comparison.left_iff {A B : SimplicialSpanOver p q} (f : Comparison A B) :
    IsKanHomotopyCartesian A.leftArrow ↔ IsKanHomotopyCartesian B.leftArrow := by
  let := f.we_a
  let := f.we_b
  exact isKanHomotopyCartesian_iff_change_totals A.left_w B.left_w f.a f.b f.a_w f.b_w f.left_w

private theorem Comparison.right_iff {A B : SimplicialSpanOver p q} (f : Comparison A B) :
    IsKanHomotopyCartesian A.rightArrow ↔ IsKanHomotopyCartesian B.rightArrow := by
  let := f.we_a
  let := f.we_c
  exact isKanHomotopyCartesian_iff_change_totals A.right_w B.right_w f.a f.c f.a_w f.c_w f.right_w

private theorem Comparison.pushout_inclusions {A B : SimplicialSpanOver p q} (f : Comparison A B)
    (w : p ≫ i = q ≫ j) [Mono A.right] [Mono B.right] :
    (IsKanHomotopyCartesian (A.inl w) ↔ IsKanHomotopyCartesian (B.inl w)) ∧
    (IsKanHomotopyCartesian (A.inr w) ↔ IsKanHomotopyCartesian (B.inr w)) := by
  let d := pushout.desc (f.b ≫ pushout.inl B.left B.right)
    (f.c ≫ pushout.inr B.left B.right) (by rw [← Category.assoc, f.left_w, Category.assoc,
       pushout.condition, ← Category.assoc, ← f.right_w, Category.assoc])
  have hd : d ≫ B.apex w = A.apex w := by
    apply pushout.hom_ext
    · simp [d, apex, reassoc_of% f.b_w]
    · simp [d, apex, reassoc_of% f.c_w]
  let := f.we_a
  let := f.we_b
  let := f.we_c
  let : WeakEquivalence d := weakEquivalence_pushout_comparison
    (IsPushout.of_hasPushout A.left A.right) (IsPushout.of_hasPushout B.left B.right)
    f.a f.b f.c d f.left_w f.right_w (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)
  exact ⟨isKanHomotopyCartesian_iff_change_totals (Arrow.w (A.inl w)) (Arrow.w (B.inl w))
    f.b d f.b_w hd (pushout.inl_desc _ _ _),
    isKanHomotopyCartesian_iff_change_totals (Arrow.w (A.inr w)) (Arrow.w (B.inr w))
    f.c d f.c_w hd (pushout.inr_desc _ _ _)⟩

private theorem exists_fibration_replacement (A : SimplicialSpanOver p q) [Mono A.right] :
    ∃ B : SimplicialSpanOver p q, Nonempty (Comparison A B) ∧ Mono B.right ∧
      Fibration B.x ∧ Fibration B.y ∧ Fibration B.z := by
  let X := MorphismProperty.factorizationData (trivialCofibrations SSet.{u})
    (fibrations SSet.{u}) A.x
  let y₀ := pushout.desc A.y (X.p ≫ p) (by rw [← Category.assoc, X.fac, A.left_w])
  let z₀ := pushout.desc A.z (X.p ≫ q) (by rw [← Category.assoc, X.fac, A.right_w])
  let Y := MorphismProperty.factorizationData (trivialCofibrations SSet.{u})
    (fibrations SSet.{u}) y₀
  let Z := MorphismProperty.factorizationData (trivialCofibrations SSet.{u})
    (fibrations SSet.{u}) z₀
  let B : SimplicialSpanOver p q :=
    { X := X.Z, Y := Y.Z, Z := Z.Z, x := X.p, y := Y.p, z := Z.p
      left := pushout.inr A.left X.i ≫ Y.i
      right := pushout.inr A.right X.i ≫ Z.i
      left_w := by rw [Category.assoc, Y.fac]; exact pushout.inr_desc _ _ _
      right_w := by rw [Category.assoc, Z.fac]; exact pushout.inr_desc _ _ _ }
  have hy : trivialCofibrations SSet.{u} (pushout.inl A.left X.i) :=
    MorphismProperty.of_isPushout (IsPushout.of_hasPushout A.left X.i) X.hi
  have hz : trivialCofibrations SSet.{u} (pushout.inl A.right X.i) :=
    MorphismProperty.of_isPushout (IsPushout.of_hasPushout A.right X.i) X.hi
  let : WeakEquivalence (pushout.inl A.left X.i) := (weakEquivalence_iff _).2 hy.2
  let : WeakEquivalence (pushout.inl A.right X.i) := (weakEquivalence_iff _).2 hz.2
  let : WeakEquivalence Y.i := (weakEquivalence_iff _).2 Y.hi.2
  let : WeakEquivalence Z.i := (weakEquivalence_iff _).2 Z.hi.2
  let : Mono (pushout.inr A.right X.i) :=
    Adhesive.mono_of_isPushout_of_mono_left (IsPushout.of_hasPushout A.right X.i)
  let : Mono Z.i := (SSet.modelCategoryQuillen.cofibration_iff _).1 ((cofibration_iff _).2 Z.hi.1)
  refine ⟨B, ⟨?_⟩, ?_, (fibration_iff _).2 X.hp, (fibration_iff _).2 Y.hp,
    (fibration_iff _).2 Z.hp⟩
  · exact
      { a := X.i
        b := pushout.inl A.left X.i ≫ Y.i
        c := pushout.inl A.right X.i ≫ Z.i
        a_w := X.fac
        b_w := by rw [Category.assoc, Y.fac]; exact pushout.inl_desc _ _ _
        c_w := by rw [Category.assoc, Z.fac]; exact pushout.inl_desc _ _ _
        left_w := by change _ = X.i ≫ pushout.inr A.left X.i ≫ Y.i
                     rw [← Category.assoc, pushout.condition, Category.assoc]
        right_w := by change _ = X.i ≫ pushout.inr A.right X.i ≫ Z.i
                      rw [← Category.assoc, pushout.condition, Category.assoc]
        we_a := (weakEquivalence_iff _).2 X.hi.2
        we_b := inferInstance
        we_c := inferInstance }
  · change Mono (pushout.inr A.right X.i ≫ Z.i)
    infer_instance

private theorem exists_minimal_replacement (A : SimplicialSpanOver p q)
    [Mono A.right] [Fibration A.x] [Fibration A.y] [Fibration A.z] :
    ∃ B C : SimplicialSpanOver p q, Nonempty (Comparison B A) ∧
      Nonempty (Comparison B C) ∧ Mono B.right ∧
      IsMinimalKanFibration C.x ∧ IsMinimalKanFibration C.y ∧ IsMinimalKanFibration C.z := by
  obtain ⟨X, ix, rx, mix, _, hx, hmx, wx, _⟩ := exists_minimalKanModel A.x
  obtain ⟨Y, iy, ry, _, _, hy, hmy, _, wy⟩ := exists_minimalKanModel A.y
  obtain ⟨Z, iz, rz, _, _, hz, hmz, _, wz⟩ := exists_minimalKanModel A.z
  let : Mono ix := mix
  let B : SimplicialSpanOver p q :=
    { X := X, Y := A.Y, Z := A.Z, x := ix ≫ A.x, y := A.y, z := A.z
      left := ix ≫ A.left, right := ix ≫ A.right
      left_w := by rw [Category.assoc, A.left_w, Category.assoc]
      right_w := by rw [Category.assoc, A.right_w, Category.assoc] }
  let C : SimplicialSpanOver p q :=
    { X := X, Y := Y, Z := Z, x := ix ≫ A.x, y := iy ≫ A.y, z := iz ≫ A.z
      left := B.left ≫ ry, right := B.right ≫ rz
      left_w := by rw [Category.assoc, hy, B.left_w]
      right_w := by rw [Category.assoc, hz, B.right_w] }
  refine ⟨B, C, ⟨?_⟩, ⟨?_⟩, ?_, hmx, hmy, hmz⟩
  · exact
      { a := ix, b := 𝟙 _, c := 𝟙 _, a_w := rfl, b_w := Category.id_comp _,
        c_w := Category.id_comp _, left_w := Category.comp_id _, right_w := Category.comp_id _,
        we_a := wx, we_b := inferInstance, we_c := inferInstance }
  · exact
      { a := 𝟙 _, b := ry, c := rz, a_w := Category.id_comp _, b_w := hy, c_w := hz,
        left_w := (Category.id_comp _).symm, right_w := (Category.id_comp _).symm,
        we_a := inferInstance, we_b := wy, we_c := wz }
  · change Mono (ix ≫ A.right)
    infer_instance

private theorem minimal_pushout_inclusions (A : SimplicialSpanOver p q) [Mono q]
    (base : IsPushout p q i j) (hX : IsMinimalKanFibration A.x)
    (hY : IsMinimalKanFibration A.y) (hZ : IsMinimalKanFibration A.z)
    (hp : IsKanHomotopyCartesian A.leftArrow) (hq : IsKanHomotopyCartesian A.rightArrow) :
    Mono A.right ∧ IsKanHomotopyCartesian (A.inl base.w) ∧
      IsKanHomotopyCartesian (A.inr base.w) := by
  have hl : IsPullback A.left A.x A.y p := isPullback_of_isKanHomotopyCartesian_minimal
    A.leftArrow hX hY hp
  have hr : IsPullback A.right A.x A.z q := isPullback_of_isKanHomotopyCartesian_minimal
    A.rightArrow hX hZ hq
  let L := A.inl base.w
  let R := A.inr base.w
  have top : IsPushout A.left A.right L.left R.left := IsPushout.of_hasPushout _ _
  have hs := (Adhesive.van_kampen' base A.left A.right L.left R.left A.x A.y A.z
    (A.apex base.w) hl hr ⟨Arrow.w L⟩ ⟨Arrow.w R⟩ top.toCommSq).1 top
  let : Fibration A.y := hY.1
  let : Fibration A.z := hZ.1
  let : Fibration (Arrow.mk (A.apex base.w)).hom := fibration_of_pushout_pullback_arms base hs.1 hs.2
  exact ⟨hr.mono_fst_of_mono, isKanHomotopyCartesian_of_isPullback L hs.1,
    isKanHomotopyCartesian_of_isPullback R hs.2⟩

private theorem pushout_inclusions (A : SimplicialSpanOver p q) [Mono q] [Mono A.right]
    (base : IsPushout p q i j) (hp : IsKanHomotopyCartesian A.leftArrow)
    (hq : IsKanHomotopyCartesian A.rightArrow) :
    IsKanHomotopyCartesian (A.inl base.w) ∧ IsKanHomotopyCartesian (A.inr base.w) := by
  obtain ⟨B, ⟨a⟩, hm, hB₀, hB₁, hB₂⟩ := A.exists_fibration_replacement
  let : Mono B.right := hm
  let : Fibration B.x := hB₀
  let : Fibration B.y := hB₁
  let : Fibration B.z := hB₂
  obtain ⟨C, D, ⟨b⟩, ⟨c⟩, hm', hD₀, hD₁, hD₂⟩ := B.exists_minimal_replacement
  let : Mono C.right := hm'
  have hpD := c.left_iff.mp (b.left_iff.mpr (a.left_iff.mp hp))
  have hqD := c.right_iff.mp (b.right_iff.mpr (a.right_iff.mp hq))
  obtain ⟨hm'', hd₀, hd₁⟩ := D.minimal_pushout_inclusions base hD₀ hD₁ hD₂ hpD hqD
  let : Mono D.right := hm''
  obtain ⟨hc₀, hc₁⟩ := c.pushout_inclusions base.w
  obtain ⟨hb₀, hb₁⟩ := b.pushout_inclusions base.w
  obtain ⟨ha₀, ha₁⟩ := a.pushout_inclusions base.w
  exact ⟨ha₀.mpr (hb₀.mp (hc₀.mpr hd₀)), ha₁.mpr (hb₁.mp (hc₁.mpr hd₁))⟩

end SimplicialSpanOver

/-- HTT Lemma 6.1.3.12. In a pushout of simplicial arrows along a
componentwise cofibration, two homotopy Cartesian inputs give two homotopy
Cartesian pushout legs. A map out of the actual pushout is homotopy
Cartesian exactly when its composites with both given legs are. -/
theorem kanHomotopyCartesian_pushout
    {P Q R M : Arrow SSet.{u}} {p : P ⟶ Q} {q : P ⟶ R}
    {i : Q ⟶ M} {j : R ⟶ M} (sq : IsPushout p q i j) [Mono q.left] [Mono q.right]
    (hp : IsKanHomotopyCartesian p) (hq : IsKanHomotopyCartesian q) :
    IsKanHomotopyCartesian i ∧ IsKanHomotopyCartesian j ∧
      ∀ {T : Arrow SSet.{u}} (r : M ⟶ T), IsKanHomotopyCartesian r ↔
        IsKanHomotopyCartesian (i ≫ r) ∧ IsKanHomotopyCartesian (j ≫ r) := by
  let A : SimplicialSpanOver p.right q.right :=
    ⟨P.left, Q.left, R.left, P.hom, Q.hom, R.hom, p.left, q.left, Arrow.w p, Arrow.w q⟩
  have base : IsPushout p.right q.right i.right j.right := sq.map Arrow.rightFunc
  have total : IsPushout p.left q.left i.left j.left := sq.map Arrow.leftFunc
  obtain ⟨h₀, h₁⟩ := A.pushout_inclusions base hp hq
  let e := total.isoPushout.inv
  have he : e ≫ M.hom = A.apex base.w := by
    apply pushout.hom_ext
    · rw [← Category.assoc, total.inl_isoPushout_inv, Arrow.w i]
      exact (pushout.inl_desc _ _ _).symm
    · rw [← Category.assoc, total.inr_isoPushout_inv, Arrow.w j]
      exact (pushout.inr_desc _ _ _).symm
  have hi : IsKanHomotopyCartesian i :=
    (isKanHomotopyCartesian_iff_change_totals (Arrow.w (A.inl base.w)) (Arrow.w i)
      (𝟙 _) e (Category.id_comp _) he
      ((total.inl_isoPushout_inv).trans (Category.id_comp _).symm)).1 h₀
  have hj : IsKanHomotopyCartesian j :=
    (isKanHomotopyCartesian_iff_change_totals (Arrow.w (A.inr base.w)) (Arrow.w j)
      (𝟙 _) e (Category.id_comp _) he
      ((total.inr_isoPushout_inv).trans (Category.id_comp _).symm)).1 h₁
  refine ⟨hi, hj, fun r ↦ ⟨fun hr ↦ ⟨fun F ↦ weakEquivalence_arrowGap_comp i r hi hr F,
    fun F ↦ weakEquivalence_arrowGap_comp j r hj hr F⟩, ?_⟩⟩
  rintro ⟨hir, hjr⟩
  exact isKanHomotopyCartesian_of_pushout_inclusions sq hp r hir hjr

end

end HigherToposTheory
