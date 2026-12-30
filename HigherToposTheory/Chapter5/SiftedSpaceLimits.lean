module

public import HigherToposTheory.Chapter5.FilteredSpaceLimitPreservation
public import HigherToposTheory.Chapter5.DiagonalCofinal
public import HigherToposTheory.Chapter4.CoproductColimits
import all HigherToposTheory.Chapter5.FilteredSpaceLimitPreservation
import all HigherToposTheory.Chapter2.CovariantPerfectness
import all HigherToposTheory.Chapter4.LimitSectionCriterion
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.SiftedColimitProducts
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.SmoothCovariantFiberEquivalence
import HigherToposTheory.Chapter3.LeftFibrationCotensor
import LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
# Sifted colimits of spaces commute with finite products

[HTT Remark 5.5.8.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=526), used in the proof
of Proposition 5.5.8.10 (4). Let `I` be a sifted simplicial set: it has a vertex and its diagonal
is cofinal. The colimit functor `Fun(I, 𝒮) ⟶ 𝒮` carries finite products to products.

The argument works with left fibrations. A family of functors `S ⟶ 𝒮` indexed by `I` is a left
fibration `m : E ⟶ S × I`, and its colimit is a left fibration `R ⟶ S` that receives a map from
`E` which is a weak equivalence on the fibres over every vertex of `S`. A diagram in `S` of shape
`A` gives the family `N` over `I` whose fibre at `i` is the space of sections of `m` over
`A × {i}`. It is the pullback of the space of sections of `E ⟶ S` over `A` along the diagonal
`I ⟶ Fun(A, I)`. The projection of this space of sections to `Fun(A, I)` is a left fibration, and
the diagonal is cofinal when `A` is a finite set, so `N` maps to the space of sections by a cofinal
map. For the cone over `A` the apex is an initial point, and evaluation
there gives the same comparison. Hence the section test for a limit cone holds for `R` when it
holds over every index.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace SiftedSpaceLimits

set_option backward.isDefEq.respectTransparency false

private abbrev W := simplicialGeometricWeakEquivalences.{u}

private instance : W.{u}.HasTwoOutOfThreeProperty := by
  have h : W.{u} = (isomorphisms _).inverseImage toKanHomotopyCategory := by
    ext A B f
    exact simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f
  rw [h]
  infer_instance

private theorem geometric_iff_of_square {A B A' B' : SSet.{u}} (e₁ : A ≅ A') (e₂ : B ≅ B')
    {f : A ⟶ B} {g : A' ⟶ B'} (h : f ≫ e₂.hom = e₁.hom ≫ g) : W f ↔ W g := by
  rw [← W.cancel_right_of_respectsIso f e₂.hom, h, W.cancel_left_of_respectsIso]

variable {S I E : SSet.{u}} (m : E ⟶ S ⊗ I)

/-! ### Families of sections over the index -/

/-- The simplicial set over `I` whose fibre at `i` is the space of sections of `m` over
`B × {i}`. -/
private abbrev family {B : SSet.{u}} (b : B ⟶ S) : SSet.{u} :=
  pullback ((ihom B).map m) (curry (b ▷ I))

private abbrev familyBase {B : SSet.{u}} (b : B ⟶ S) : family m b ⟶ I :=
  pullback.snd _ _

private theorem curry_whisker_fst {B : SSet.{u}} (b : B ⟶ S) :
    curry (b ▷ I) ≫ (ihom B).map (fst S I) =
      stdSimplex.isTerminalObj₀.from I ≫ functionSpaceDiagramPoint b := by
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_curry,
    show stdSimplex.isTerminalObj₀.from I = SSet.const (stdSimplex.obj₀Equiv.symm 0) from
      stdSimplex.isTerminalObj₀.hom_ext _ _, uncurry_functionSpaceDiagramPoint]
  simp

/-- A family of sections is a section of the total space over `S`. -/
private def familyToSections {B : SSet.{u}} (b : B ⟶ S) :
    family m b ⟶ sectionSpace (m ≫ fst S I) b :=
  pullback.lift (pullback.fst _ _) (stdSimplex.isTerminalObj₀.from _) (by
    rw [Functor.map_comp, ← Category.assoc, pullback.condition, Category.assoc,
      curry_whisker_fst, ← Category.assoc]
    congr 1)

private def familyRestriction {A B : SSet.{u}} (i : A ⟶ B) (b : B ⟶ S) :
    family m b ⟶ family m (i ≫ b) :=
  pullback.lift (pullback.fst _ _ ≫ (pre i).app E) (pullback.snd _ _) (by
    rw [Category.assoc, ← (pre i).naturality m, ← Category.assoc, pullback.condition,
      Category.assoc]
    congr 1
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, uncurry_curry, comp_whiskerRight])

private theorem familyRestriction_base {A B : SSet.{u}} (i : A ⟶ B) (b : B ⟶ S) :
    familyRestriction m i b ≫ familyBase m (i ≫ b) = familyBase m b :=
  pullback.lift_snd _ _ _

private theorem familyToSections_restriction {A B : SSet.{u}} (i : A ⟶ B) (b : B ⟶ S) :
    familyToSections m b ≫ sectionSpaceRestriction i (m ≫ fst S I) b =
      familyRestriction m i b ≫ familyToSections m (i ≫ b) := by
  apply pullback.hom_ext
  · simp [familyToSections, sectionSpaceRestriction, familyRestriction]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Pair a diagram in `I` with the fixed diagram `b` in `S`. -/
private def pairWith {B : SSet.{u}} (b : B ⟶ S) : (ihom B).obj I ⟶ (ihom B).obj (S ⊗ I) :=
  curry (lift (fst B _ ≫ b) ((ihom.ev B).app I))

private theorem functorDiagonal_pairWith {B : SSet.{u}} (b : B ⟶ S) :
    functorDiagonal B I ≫ pairWith (I := I) b = curry (b ▷ I) := by
  apply uncurry_injective
  rw [uncurry_natural_left, pairWith, uncurry_curry, uncurry_curry]
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · have h := uncurry_functorDiagonal B I
    rw [uncurry_eq] at h
    simpa using h

private theorem isPullback_pairWith {B : SSet.{u}} (b : B ⟶ S) :
    IsPullback (pairWith (I := I) b) (stdSimplex.isTerminalObj₀.from _)
      ((ihom B).map (fst S I)) (functionSpaceDiagramPoint b) := by
  have hpt {T : SSet.{u}} (k : T ⟶ Δ[0]) :
      uncurry (k ≫ functionSpaceDiagramPoint b) = fst B T ≫ b := by
    rw [show k = SSet.const (stdSimplex.obj₀Equiv.symm 0) from
      stdSimplex.isTerminalObj₀.hom_ext _ _, uncurry_functionSpaceDiagramPoint]
  have hsnd : pairWith (I := I) b ≫ (ihom B).map (snd S I) = 𝟙 _ := by
    apply uncurry_injective
    rw [uncurry_natural_right, pairWith, uncurry_curry, lift_snd, uncurry_id_eq_ev]
  apply IsPullback.mk'
  · apply uncurry_injective
    rw [uncurry_natural_right, pairWith, uncurry_curry, lift_fst, hpt]
  · intro T f g h _
    have := congrArg (· ≫ (ihom B).map (snd S I)) h
    simpa only [Category.assoc, hsnd, Category.comp_id] using this
  · intro T f k h
    refine ⟨f ≫ (ihom B).map (snd S I), ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    apply uncurry_injective
    have h' := congrArg uncurry h
    rw [uncurry_natural_right, hpt] at h'
    rw [uncurry_natural_left, pairWith, uncurry_curry]
    apply CartesianMonoidalCategory.hom_ext
    · simp [h']
    · rw [Category.assoc, lift_snd, ← uncurry_eq, uncurry_natural_right]

/-- The index coordinate of a section of the total space. -/
private def sectionIndex {B : SSet.{u}} (b : B ⟶ S) :
    sectionSpace (m ≫ fst S I) b ⟶ (ihom B).obj I :=
  pullback.fst _ _ ≫ (ihom B).map (m ≫ snd S I)

private theorem isPullback_sectionIndex {B : SSet.{u}} (b : B ⟶ S) :
    IsPullback (pullback.fst ((ihom B).map (m ≫ fst S I)) (functionSpaceDiagramPoint b))
      (sectionIndex m b) ((ihom B).map m) (pairWith b) := by
  have w : pullback.fst ((ihom B).map (m ≫ fst S I)) (functionSpaceDiagramPoint b) ≫
      (ihom B).map m = sectionIndex m b ≫ pairWith b := by
    apply uncurry_injective
    have h := congrArg uncurry (pullback.condition
      (f := (ihom B).map (m ≫ fst S I)) (g := functionSpaceDiagramPoint b))
    rw [uncurry_natural_right] at h
    rw [show pullback.snd ((ihom B).map (m ≫ fst S I)) (functionSpaceDiagramPoint b) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) from stdSimplex.isTerminalObj₀.hom_ext _ _,
      uncurry_functionSpaceDiagramPoint] at h
    rw [uncurry_natural_right, uncurry_natural_left, pairWith, uncurry_curry]
    apply CartesianMonoidalCategory.hom_ext
    · simp [h]
    · rw [Category.assoc, Category.assoc, lift_snd, ← uncurry_eq, sectionIndex,
        uncurry_natural_right]
  apply IsPullback.of_bot _ w (isPullback_pairWith b)
  have hsq := IsPullback.of_hasPullback ((ihom B).map (m ≫ fst S I)) (functionSpaceDiagramPoint b)
  rw [show sectionIndex m b ≫ stdSimplex.isTerminalObj₀.from _ =
    pullback.snd _ _ from stdSimplex.isTerminalObj₀.hom_ext _ _, ← Functor.map_comp]
  exact hsq

/-- Families of sections are the sections whose index coordinate is constant. -/
private theorem isPullback_familyToSections {B : SSet.{u}} (b : B ⟶ S) :
    IsPullback (familyToSections m b) (familyBase m b) (sectionIndex m b)
      (functorDiagonal B I) := by
  have hf : familyToSections m b ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  apply IsPullback.of_right _ _ (isPullback_sectionIndex m b)
  · rw [hf, functorDiagonal_pairWith]
    exact IsPullback.of_hasPullback _ _
  · rw [sectionIndex, reassoc_of% hf, Functor.map_comp, ← Category.assoc, pullback.condition,
      Category.assoc]
    congr 1

variable {m}

private theorem isCofinal_familyToSections (hm : leftFibrations m) {B : SSet.{u}} (b : B ⟶ S)
    (hB : IsCofinal (functorDiagonal B I)) : IsCofinal (familyToSections m b) := by
  apply IsCofinal.of_isPullback_isSmooth (isPullback_familyToSections m b).flip hB
  apply isSmooth_of_isLeftFibration
  exact (isLeftFibration_iff_leftFibrations _).2 (leftFibrations.of_isPullback
    (isPullback_sectionIndex m b) (leftFibrations_ihom_map B hm))

private theorem point_family {B : SSet.{u}} (b : B ⟶ S) (v : (Δ[0] : SSet.{u}) ⟶ I) :
    v ≫ curry (b ▷ I) = functionSpaceDiagramPoint (b ≫ verticalColumn v) := by
  apply uncurry_injective
  have h := uncurry_functionSpaceDiagramPoint (b ≫ verticalColumn v) (Δ[0] : SSet.{u})
  rw [show SSet.const (stdSimplex.obj₀Equiv.symm 0) = 𝟙 (Δ[0] : SSet.{u}) from
    stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at h
  rw [h, uncurry_natural_left, uncurry_curry]
  apply CartesianMonoidalCategory.hom_ext
  · simp [verticalColumn]
  · rw [Category.assoc, whiskerRight_snd, whiskerLeft_snd]
    simp only [verticalColumn, Category.assoc, lift_snd]
    simp only [← Category.assoc]
    congr 1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem leftFibrations_familyBase (hm : leftFibrations m) {B : SSet.{u}} (b : B ⟶ S) :
    leftFibrations (familyBase m b) :=
  leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) (leftFibrations_ihom_map B hm)

/-- Restriction of families of sections is an equivalence if it is one over every index. -/
private theorem geometric_familyRestriction (hm : leftFibrations m) {A B : SSet.{u}} (i : A ⟶ B)
    (b : B ⟶ S)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ I, W (sectionSpaceRestriction i m (b ≫ verticalColumn v))) :
    W (familyRestriction m i b) := by
  let P := Over.mk (familyBase m b)
  let Q := Over.mk (familyBase m (i ≫ b))
  let f : P ⟶ Q := Over.homMk (familyRestriction m i b) (familyRestriction_base m i b)
  have hP : leftFibrations P.hom := leftFibrations_familyBase hm b
  have hQ : leftFibrations Q.hom := leftFibrations_familyBase hm (i ≫ b)
  apply simplicialGeometricWeakEquivalences_of_covariantHEquivalences_of_leftFibration f hQ
  refine (covariantHEquivalences_iff_geometric_vertexFibres f hP hQ).2 fun v ↦ ?_
  have sq₁ := ((IsPullback.of_hasPullback (familyBase m b) v).flip.paste_vert
    (IsPullback.of_hasPullback ((ihom B).map m) (curry (b ▷ I))).flip).flip
  have sq₂ := ((IsPullback.of_hasPullback (familyBase m (i ≫ b)) v).flip.paste_vert
    (IsPullback.of_hasPullback ((ihom A).map m) (curry ((i ≫ b) ▷ I))).flip).flip
  rw [point_family] at sq₁ sq₂
  let e₁ := sq₁.isoPullback
  let e₂ : _ ≅ sectionSpace m (i ≫ b ≫ verticalColumn v) := sq₂.isoPullback
  have h₁ : e₁.hom ≫ pullback.fst _ _ = _ := sq₁.isoPullback_hom_fst
  have h₂ : e₂.hom ≫ pullback.fst _ _ = _ := sq₂.isoPullback_hom_fst
  have comm : ((Over.pullback v).map f).left ≫ e₂.hom =
      e₁.hom ≫ sectionSpaceRestriction i m (b ≫ verticalColumn v) := by
    apply pullback.hom_ext
    · rw [Category.assoc, h₂, Category.assoc, sectionSpaceRestriction, pullback.lift_fst,
        reassoc_of% h₁]
      change ((Over.pullback v).map f).left ≫ pullback.fst Q.hom v ≫ _ = _
      have hf : ((Over.pullback v).map f).left ≫ pullback.fst Q.hom v =
          pullback.fst P.hom v ≫ familyRestriction m i b := pullback.lift_fst _ _ _
      rw [reassoc_of% hf, familyRestriction, pullback.lift_fst]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact (geometric_iff_of_square e₁ e₂ comm).2 (h v)

/-! ### Sections over points and over finite sets of points -/

/-- Over a point, sections of a map are its fibre. -/
private theorem geometric_postcompose_point {P Q : Over S} (f : P ⟶ Q)
    (v : (Δ[0] : SSet.{u}) ⟶ S) :
    W (sectionSpacePostcompose P.hom Q.hom f.left f.w v) ↔
      W ((Over.pullback v).map f).left := by
  have comm : sectionSpacePostcompose P.hom Q.hom f.left f.w v ≫
      (pointSectionSpaceIso Q.hom v).hom =
      (pointSectionSpaceIso P.hom v).hom ≫ ((Over.pullback v).map f).left := by
    apply pullback.hom_ext
    · have hf : ((Over.pullback v).map f).left ≫ pullback.fst Q.hom v =
          pullback.fst P.hom v ≫ f.left := pullback.lift_fst _ _ _
      rw [Category.assoc, pointSectionSpaceIso_hom_fst, Category.assoc, hf,
        ← Category.assoc (pointSectionSpaceIso P.hom v).hom, pointSectionSpaceIso_hom_fst,
        sectionSpacePostcompose, pullback.lift_fst_assoc, Category.assoc, Category.assoc]
      congr 1
      exact pointCotensorNatIso.hom.naturality _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact geometric_iff_of_square _ _ comm

/-- Over a finite set of points, a map that is an equivalence on the fibres is an equivalence on
the spaces of sections. -/
private theorem geometric_postcompose_finite {P Q : Over S} (f : P ⟶ Q) {α : Type u} [Finite α]
    {c : Cofan fun _ : α ↦ (Δ[0] : SSet.{u})} (hc : IsColimit c) (b : c.pt ⟶ S)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ S, W ((Over.pullback v).map f).left) :
    W (sectionSpacePostcompose P.hom Q.hom f.left f.w b) := by
  let K := toKanHomotopyCategory.{u}
  let : PreservesFiniteProducts K := toKanHomotopyCategory_preservesFiniteProducts
  have hP := isLimitFanMkObjOfIsLimit K _ _ (isLimitSectionSpaceFan hc P.hom b)
  have hQ := isLimitFanMkObjOfIsLimit K _ _ (isLimitSectionSpaceFan hc Q.hom b)
  let g := sectionSpacePostcompose P.hom Q.hom f.left f.w b
  let k (a : α) := sectionSpacePostcompose P.hom Q.hom f.left f.w (c.inj a ≫ b)
  have hk (a : α) : IsIso (K.map (k a)) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      ((geometric_postcompose_point f _).2 (h _))
  have comm (a : α) : K.map g ≫ K.map (sectionSpaceRestriction (c.inj a) Q.hom b) =
      K.map (sectionSpaceRestriction (c.inj a) P.hom b) ≫ K.map (k a) := by
    rw [← K.map_comp, ← K.map_comp, sectionSpaceRestriction_postcompose]
  apply simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map
  refine ⟨hP.lift (Fan.mk _ fun a ↦ K.map (sectionSpaceRestriction (c.inj a) Q.hom b) ≫
    inv (K.map (k a))), ?_, ?_⟩
  · refine Fan.IsLimit.hom_ext hP _ _ fun a ↦ ?_
    change (K.map g ≫ _) ≫ K.map (sectionSpaceRestriction (c.inj a) P.hom b) = 𝟙 _ ≫ _
    rw [Category.assoc, show hP.lift _ ≫ K.map (sectionSpaceRestriction (c.inj a) P.hom b) =
      K.map (sectionSpaceRestriction (c.inj a) Q.hom b) ≫ inv (K.map (k a)) from
      hP.fac _ ⟨a⟩, reassoc_of% comm a, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
    rfl
  · refine Fan.IsLimit.hom_ext hQ _ _ fun a ↦ ?_
    change (_ ≫ K.map g) ≫ K.map (sectionSpaceRestriction (c.inj a) Q.hom b) = 𝟙 _ ≫ _
    rw [Category.assoc, comm, reassoc_of% (show hP.lift _ ≫
      K.map (sectionSpaceRestriction (c.inj a) P.hom b) =
      K.map (sectionSpaceRestriction (c.inj a) Q.hom b) ≫ inv (K.map (k a)) from
      hP.fac _ ⟨a⟩), Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
    rfl

/-- Restriction of sections along a left anodyne point is an equivalence. -/
private theorem geometric_restriction_point {P B : SSet.{u}} {p : P ⟶ S} (hp : leftFibrations p)
    (b : B ⟶ S) (v : (Δ[0] : SSet.{u}) ⟶ B) (hv : leftAnodyneExtensions v) :
    W (sectionSpaceRestriction v p b) := by
  have ht := rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne p hp b v hv
  rw [pointSectionEvaluation] at ht
  have ht' : trivialKanFibrations
      (sectionSpaceRestriction v p b ≫ (pointSectionSpaceIso p _).hom) := by
    simpa only [SSet.rlp_monomorphisms] using ht
  exact (W.cancel_right_of_respectsIso _ (pointSectionSpaceIso p _).hom).1
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations ht')

private theorem isCofinal_functorDiagonal_point :
    IsCofinal (functorDiagonal (Δ[0] : SSet.{u}) I) := by
  let z := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  have : IsIso (evalAtVertex z I) := isIso_evalAtVertex_point z
  have h : functorDiagonal (Δ[0] : SSet.{u}) I ≫ evalAtVertex z I = 𝟙 I := by
    rw [comp_evalAtVertex, uncurry_functorDiagonal, lift_snd]
  have : IsIso (functorDiagonal (Δ[0] : SSet.{u}) I) := by
    have : IsIso (functorDiagonal (Δ[0] : SSet.{u}) I ≫ evalAtVertex z I) := h ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (evalAtVertex z I)
  exact isCofinal_of_isIso _

/-! ### Cofinality of the diagonals of finite powers -/

/-- If the binary diagonal of `I` is cofinal and `I` is weakly contractible, then so is the
diagonal of every finite power, for every choice of the power. -/
private theorem isCofinal_powerDiagonal (hI : IsWeaklyContractible I)
    (hd : IsCofinal (lift (𝟙 I) (𝟙 I))) (α : Type u) [Finite α] :
    ∀ (c : Fan fun _ : α ↦ I) (_ : IsLimit c) (d : I ⟶ c.pt), (∀ a, d ≫ c.proj a = 𝟙 I) →
      IsCofinal d := by
  induction α using Finite.induction_empty_option with
  | of_equiv e h =>
    intro c hc d hd
    let c' : Fan fun _ ↦ I := Fan.mk c.pt fun a ↦ c.proj (e a)
    have hc' : IsLimit c' := Fan.IsLimit.mk _
      (fun s ↦ Fan.IsLimit.lift hc fun b ↦ s.proj (e.symm b))
      (fun s a ↦ (Fan.IsLimit.fac hc _ _).trans (by rw [e.symm_apply_apply]))
      (fun s k hk ↦ Fan.IsLimit.hom_ext hc _ _ fun b ↦ by
        rw [Fan.IsLimit.fac, ← hk (e.symm b)]
        change _ = k ≫ c.proj (e (e.symm b))
        rw [e.apply_symm_apply])
    exact h c' hc' d fun a ↦ hd (e a)
  | h_empty =>
    intro c hc d _
    have hT : IsTerminal c.pt := IsTerminal.ofUniqueHom (fun X ↦ Fan.IsLimit.lift hc PEmpty.rec)
      (fun X k ↦ Fan.IsLimit.hom_ext hc _ _ PEmpty.rec)
    let e := stdSimplex.isTerminalObj₀.uniqueUpToIso hT
    rw [hT.hom_ext d (stdSimplex.isTerminalObj₀.from I ≫ e.hom)]
    exact ((isCofinal_terminal_iff_isWeaklyContractible I).2 hI).comp (isCofinal_of_isIso _)
  | h_option h =>
    rename_i β _
    intro c hc d hd'
    let P := ∏ᶜ fun _ : β ↦ I
    let d' : I ⟶ P := Pi.lift fun _ ↦ 𝟙 I
    have hd'' : IsCofinal d' := h (limit.cone _) (limit.isLimit _) d' fun b ↦ Pi.lift_comp_π _ b
    let g : c.pt ⟶ I ⊗ P := lift (c.proj none) (Pi.lift fun b ↦ c.proj (some b))
    let k : I ⊗ P ⟶ c.pt := Fan.IsLimit.lift hc fun o ↦
      Option.rec (fst I P) (fun b ↦ snd I P ≫ Pi.π (fun _ : β ↦ I) b) o
    have : IsIso g := by
      refine ⟨k, Fan.IsLimit.hom_ext hc _ _ ?_, ?_⟩
      · rintro (_ | b)
        · simp [k, g, Fan.IsLimit.fac]
        · simp [k, g, Fan.IsLimit.fac]
      · apply CartesianMonoidalCategory.hom_ext
        · simp [k, g, Fan.IsLimit.fac]
        · refine Pi.hom_ext _ _ fun b ↦ ?_
          simp [k, g, Fan.IsLimit.fac]
    have hg : d ≫ g = lift (𝟙 I) (𝟙 I) ≫ (I ◁ d') := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [g, hd']
      · refine Pi.hom_ext _ _ fun b ↦ ?_
        simp [g, d', hd']
    have h' : IsCofinal (d ≫ g) := hg ▸ hd.comp (hd''.whiskerLeft I)
    have := h'.comp (isCofinal_of_isIso (inv g))
    simpa using this

/-- Diagrams in `I` on a set of points are families of points of `I`. -/
private theorem isCofinal_functorDiagonal_finite (hI : IsWeaklyContractible I)
    (hd : IsCofinal (lift (𝟙 I) (𝟙 I))) {α : Type u} [Finite α]
    {c : Cofan fun _ : α ↦ (Δ[0] : SSet.{u})} (hc : IsColimit c) :
    IsCofinal (functorDiagonal c.pt I) := by
  let w (a : α) : c.pt _⦋0⦌ := SSet.yonedaEquiv (c.inj a)
  have hw {T : SSet.{u}} (a : α) (f : T ⟶ (ihom c.pt).obj I) :
      f ≫ evalAtVertex (w a) I = lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T) ≫
        c.inj a ▷ T ≫ uncurry f := by
    rw [comp_evalAtVertex, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_fst, Category.assoc, whiskerRight_fst, lift_fst_assoc]
      exact (terminalFrom_comp_point _).symm
    · simp
  have hprobe {T : SSet.{u}} (g : (Δ[0] : SSet.{u}) ⊗ T ⟶ I) :
      snd _ T ≫ lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T) ≫ g = g := by
    rw [← Category.assoc]
    convert Category.id_comp g using 2
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  let F : Fan fun _ : α ↦ I := Fan.mk ((ihom c.pt).obj I) fun a ↦ evalAtVertex (w a) I
  have hT (T : SSet.{u}) := isColimitCofanMkObjOfIsColimit (tensorRight T) _ _
    (hc.ofIsoColimit (Cofan.ext (Iso.refl _) (fun a ↦ Category.comp_id _)) :
      IsColimit (Cofan.mk c.pt c.inj))
  have hF : IsLimit F := by
    refine Fan.IsLimit.mk _
      (fun s ↦ curry (Cofan.IsColimit.desc (hT s.pt) fun a ↦ snd _ _ ≫ s.proj a)) ?_ ?_
    · intro s a
      change _ ≫ evalAtVertex (w a) I = _
      rw [hw, uncurry_curry]
      have h := Cofan.IsColimit.fac (hT s.pt) (fun a ↦ snd _ _ ≫ s.proj a) a
      exact (congrArg (lift (stdSimplex.isTerminalObj₀.from s.pt) (𝟙 s.pt) ≫ ·) h).trans (by simp)
    · intro s k hk
      apply uncurry_injective
      rw [uncurry_curry]
      refine Cofan.IsColimit.hom_ext (hT s.pt) _ _ fun a ↦ ?_
      refine Eq.trans ?_ (Cofan.IsColimit.fac (hT s.pt) (fun a ↦ snd _ _ ≫ s.proj a) a).symm
      change c.inj a ▷ s.pt ≫ uncurry k = _
      rw [← hk a, ← hprobe (c.inj a ▷ s.pt ≫ uncurry k)]
      change _ = snd _ _ ≫ k ≫ evalAtVertex (w a) I
      rw [hw]
  refine isCofinal_powerDiagonal hI hd α F hF _ fun a ↦ ?_
  change functorDiagonal c.pt I ≫ evalAtVertex (w a) I = _
  rw [comp_evalAtVertex, uncurry_functorDiagonal, lift_snd]

/-- **The comparison of sections.** Let `m : E ⟶ S × I` be a left fibration and let `R` be a left
fibration over `S` that receives a map from `E` which is an equivalence on every fibre, so that the
fibre of `R` at `s` is a colimit over `I` of the fibres of `m` at the points `(s, i)`. Let `A` be a
finite set of points of `B`, where `B` has an initial point. If the restriction of sections from `B`
to `A` is an equivalence over every index, and the diagonal of `I` in the power indexed by `A` is
cofinal, then the restriction of sections of `R` is an equivalence. -/
private theorem geometric_restriction_of_index (hm : leftFibrations m) {α : Type u} [Finite α]
    {c : Cofan fun _ : α ↦ (Δ[0] : SSet.{u})} (hc : IsColimit c) {B : SSet.{u}} (i : c.pt ⟶ B)
    (v₀ : (Δ[0] : SSet.{u}) ⟶ B) (hv₀ : leftAnodyneExtensions v₀) (b : B ⟶ S)
    (hI : IsCofinal (functorDiagonal c.pt I)) {R : Over S} (hR : leftFibrations R.hom)
    (r : Over.mk (m ≫ fst S I) ⟶ R)
    (hr : ∀ v : (Δ[0] : SSet.{u}) ⟶ S, W ((Over.pullback v).map r).left)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ I, W (sectionSpaceRestriction i m (b ≫ verticalColumn v))) :
    W (sectionSpaceRestriction i R.hom b) := by
  let M := Over.mk (m ≫ fst S I)
  let t {A : SSet.{u}} (a : A ⟶ S) : family m a ⟶ sectionSpace R.hom a :=
    familyToSections m a ≫ sectionSpacePostcompose M.hom R.hom r.left r.w a
  have ht {A : SSet.{u}} (k : A ⟶ B) :
      t b ≫ sectionSpaceRestriction k R.hom b = familyRestriction m k b ≫ t (k ≫ b) := by
    dsimp only [t]
    rw [Category.assoc, ← sectionSpaceRestriction_postcompose, ← Category.assoc,
      show familyToSections m b ≫ sectionSpaceRestriction k M.hom b = _ from
        familyToSections_restriction m k b, Category.assoc]
  have hPoint : W (t (v₀ ≫ b)) := W.comp_mem _ _
    (simplicialGeometricWeakEquivalences_of_isCofinal
      (isCofinal_familyToSections hm _ isCofinal_functorDiagonal_point))
    ((geometric_postcompose_point r _).2 (hr _))
  have hFinite : W (t (i ≫ b)) := W.comp_mem _ _
    (simplicialGeometricWeakEquivalences_of_isCofinal (isCofinal_familyToSections hm _ hI))
    (geometric_postcompose_finite r hc _ hr)
  have hWhole : W (t b) := by
    refine W.of_postcomp _ (sectionSpaceRestriction v₀ R.hom b)
      (geometric_restriction_point hR b v₀ hv₀) ?_
    rw [ht]
    exact W.comp_mem _ _ (geometric_familyRestriction hm v₀ b fun v ↦
      geometric_restriction_point hm _ v₀ hv₀) hPoint
  refine W.of_precomp (t b) _ hWhole ?_
  rw [ht]
  exact W.comp_mem _ _ (geometric_familyRestriction hm i b h) hFinite

/-! ### The apex column of a family of colimit cones -/

private theorem isPullback_restrictedFamily {D J : SSet.{u}} (p : E ⟶ S ⊗ D) (j : J ⟶ D) :
    IsPullback (pullback.snd j (p ≫ snd S D))
      (lift (pullback.snd j (p ≫ snd S D) ≫ p ≫ fst S D) (pullback.fst j (p ≫ snd S D)))
      p (S ◁ j) := by
  have hBottom : IsPullback (snd S J) (S ◁ j) j (snd S D) := by
    apply IsPullback.mk' (by simp)
    · intro Y f g hf hg
      apply CartesianMonoidalCategory.hom_ext
      · simpa using congrArg (· ≫ fst S D) hg
      · exact hf
    · intro Y f g h
      refine ⟨lift (g ≫ fst S D) f, by simp, ?_⟩
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simpa using h
  have hOuter : IsPullback (pullback.snd j (p ≫ snd S D))
      (lift (pullback.snd j (p ≫ snd S D) ≫ p ≫ fst S D) (pullback.fst j (p ≫ snd S D)) ≫ snd S J)
      (p ≫ snd S D) j := by
    simpa using (IsPullback.of_hasPullback j (p ≫ snd S D)).flip
  exact hOuter.of_bot (by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [pullback.condition]) hBottom.flip

/-- Between Kan complexes of sections, weak equivalences are homotopy equivalences. -/
private theorem geometric_restriction_iff {P A B : SSet.{u}} {p : P ⟶ S} (hp : leftFibrations p)
    (b : B ⟶ S) (i : A ⟶ B) : W (sectionSpaceRestriction i p b) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction i p b) := by
  let : (sectionSpace p b).KanComplex := kanComplex_sectionSpace_left hp b
  let : (sectionSpace p (i ≫ b)).KanComplex := kanComplex_sectionSpace_left hp _
  exact (hasSimplicialHomotopyInverse_iff_geometric _).symm

private theorem geometric_restriction_apex [S.Quasicategory]
    {p : E ⟶ S ⊗ simplicialRightCone I} (hp : leftFibrations p) (hI : IsWeaklyContractible I)
    (hd : IsCofinal (lift (𝟙 I) (𝟙 I))) {α : Type u} [Finite α]
    {c : Cofan fun _ : α ↦ (Δ[0] : SSet.{u})} (hc : IsColimit c) {B : SSet.{u}} (i : c.pt ⟶ B)
    (v₀ : (Δ[0] : SSet.{u}) ⟶ B) (hv₀ : leftAnodyneExtensions v₀) (b : B ⟶ S)
    (hRows : ∀ v, W (pullback.fst (rowProjection p v) (simplicialRightConeDiagram.app I)))
    (hColumns : ∀ v : (Δ[0] : SSet.{u}) ⟶ I, W (sectionSpaceRestriction i p
      (b ≫ verticalColumn (v ≫ simplicialRightConeDiagram.app I)))) :
    W (sectionSpaceRestriction i (columnObject p (simplicialRightConePoint.app I)).hom b) := by
  let D := simplicialRightCone I
  let J := simplicialRightConeDiagram.app I
  let j := simplicialRightConePoint.app I
  let F := restrictProjection (p ≫ fst S D) (p ≫ snd S D)
  let T := F.obj (Over.mk (𝟙 D))
  let U := (leftFibrationReplacement S).obj T
  let η : T ⟶ U := (leftFibrationReplacementUnit S).app T
  have hU : leftFibrations U.hom := leftFibrations_leftFibrationReplacement T
  let g : F.obj (Over.mk J) ⟶ U := F.map (entireShape J) ≫ η
  have hg : covariantHEquivalences S g := covariantHEquivalences_comp
    (covariantHEquivalences_restrictProjection hp _ (fun v ↦
      (geometric_pullback_entireShape_iff J (rowProjection p v)).2 (hRows v)))
    (leftFibrationReplacementUnit_covariant T)
  have hgFib := (covariantHEquivalences_iff_geometric_vertexFibers_of_smooth g
    (isSmooth_restrictProjection hp _)
    (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hU))).1 hg
  let m : pullback J (p ≫ snd S D) ⟶ S ⊗ I :=
    lift (pullback.snd J (p ≫ snd S D) ≫ p ≫ fst S D) (pullback.fst J (p ≫ snd S D))
  have hsq := isPullback_restrictedFamily p J
  have hm : leftFibrations m := leftFibrations.of_isPullback hsq hp
  let e : Over.mk (m ≫ fst S I) ≅ F.obj (Over.mk J) :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ pullback.snd J (p ≫ snd S D) ≫ p ≫ fst S D = m ≫ fst S I
      rw [Category.id_comp, lift_fst])
  have hj : IsCofinal j := isCofinal_of_isRightAnodyne
    ((isRightAnodyne_iff_rightAnodyneExtensions j).2
    (rightAnodyneExtensions_simplicialJoinInr_point I))
  have hQ := leftFibrations_columnObject hp j
  have hz := zigzag_leftFibrationReplacement (F.map (entireShape j)) hQ
    (covariantHEquivalences_restrictProjection_of_cofinal hp (entireShape j) hj)
  refine (geometric_restriction_iff hQ b i).2 ((hz.sectionRestriction_iff b i).2
    ((geometric_restriction_iff hU b i).1 ?_))
  refine geometric_restriction_of_index hm hc i v₀ hv₀ b
    (isCofinal_functorDiagonal_finite hI hd hc) hU (e.hom ≫ g) (fun v ↦ ?_) (fun v ↦ ?_)
  · obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective v
    rw [SSet.yonedaEquiv_symm_zero, Functor.map_comp, Over.comp_left]
    exact W.comp_mem _ _ (W.of_isIso _) (hgFib s)
  · refine (LocalEquivalences.geometric_restrict_of_baseChange hsq (b ≫ verticalColumn v) i).2 ?_
    have h : (b ≫ verticalColumn v) ≫ S ◁ J = b ≫ verticalColumn (v ≫ J) := by
      rw [Category.assoc]
      congr 1
    rw [h]
    exact hColumns v

private theorem column_apex {S I : SSet.{u + 1}}
    (c : simplicialRightCone I ⟶ (ihom S).obj spaces.{u}) :
    verticalColumn (simplicialRightConePoint.app I) ≫ uncurry c =
      (SSet.functionSpaceVertexEquiv S spaces.{u}).symm (colimitConeApex c) :=
  verticalColumn_uncurry c _

private theorem column_index {S I : SSet.{u + 1}}
    (c : simplicialRightCone I ⟶ (ihom S).obj spaces.{u}) (v : I _⦋0⦌) :
    verticalColumn (SSet.const v ≫ simplicialRightConeDiagram.app I) ≫ uncurry c =
      (SSet.functionSpaceVertexEquiv S spaces.{u}).symm
        ((simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) v) := by
  refine (verticalColumn_uncurry c _).trans ?_
  rw [← SSet.yonedaEquiv_symm_zero, Category.assoc, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]
  rfl

end SiftedSpaceLimits

open SiftedSpaceLimits in
/-- Let `I` be sifted: it has a vertex and its diagonal is cofinal. A colimit indexed by `I` of
functors from an ∞-category `S` to spaces carries a finite product cone in `S` to a product, if
each of the functors does. -/
theorem isProductDiagram_colimitConeApex_of_sifted {S I : SSet.{u + 1}} [S.Quasicategory]
    [FunctorToTypes.Small.{u} I] (hv : Nonempty (I _⦋0⦌)) (hd : IsCofinal (lift (𝟙 I) (𝟙 I)))
    {c : simplicialRightCone I ⟶ functorSimplicialSet S spaces.{u}} (hc : IsColimitDiagram c)
    {A : Type (u + 1)} [Finite A] (q : simplicialLeftCone (nerve (Discrete A)) ⟶ S)
    (hq : ∀ v : I _⦋0⦌, IsProductDiagram (q ≫ (SSet.functionSpaceVertexEquiv S spaces.{u}).symm
      ((simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) v))) :
    IsProductDiagram
      (q ≫ (SSet.functionSpaceVertexEquiv S spaces.{u}).symm (colimitConeApex c)) := by
  let K := nerve (Discrete A)
  let j := simplicialRightConePoint.app I
  let e := discreteNerveIsoCoproduct A
  let d : Cofan fun _ : A ↦ (Δ[0] : SSet.{u + 1}) := Cofan.mk K fun a ↦
    Sigma.ι (fun _ : A ↦ (Δ[0] : SSet.{u + 1})) a ≫ e.inv
  have hdc : IsColimit d := (coproductIsCoproduct _).ofIsoColimit
    (Cofan.ext e.symm fun a ↦ rfl)
  have hp := leftFibrations_pointedFamily (uncurry c)
  have h := geometric_restriction_apex hp
    (weaklyContractible_of_cofinal_diagonal hv hd) hd hdc (simplicialLeftConeDiagram.app K)
    (simplicialJoinInl (Δ[0] : SSet.{u + 1}) K) (leftAnodyneExtensions_simplicialJoinInl_point K) q
    (fun v ↦ geometric_row_of_isColimitDiagram c v ((isColimitDiagram_functorSpaces_iff c).1 hc v))
    (fun v ↦ by
      obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.symm.surjective v
      refine (LocalEquivalences.geometric_restrict_of_baseChange
        (isPullback_verticalColumn _ _) q _).1 ((geometric_restriction_iff
          (leftFibrations_columnObject hp _) q _).2
            ((isLimitDiagram_iff_columnSectionRestriction (uncurry c) _ q).1 ?_))
      rw [SSet.yonedaEquiv_symm_zero]
      exact (congrArg (fun f ↦ IsLimitDiagram (q ≫ f)) (column_index c v)).mpr (hq v))
  have hh := (isLimitDiagram_iff_columnSectionRestriction (uncurry c) j q).2
    ((geometric_restriction_iff (leftFibrations_columnObject hp j) q _).1 h)
  exact (congrArg (fun f ↦ IsLimitDiagram (q ≫ f)) (column_apex c)).mp hh

open SiftedSpaceLimits in
/-- The conclusion of HTT Lemma 5.5.8.11 for spaces (see Remark 5.5.8.12). Let `I` be sifted: it
has a vertex and its diagonal is cofinal. Then the colimit functor from diagrams of spaces indexed
by `I` to spaces carries every finite product to a product. -/
theorem isProductDiagram_spaceColimitFunctor_of_sifted {I : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} I] (hv : Nonempty (I _⦋0⦌))
    (hd : IsCofinal (lift (𝟙 I) (𝟙 I))) {A : Type (u + 1)} [Finite A]
    (q : simplicialLeftCone (nerve (Discrete A)) ⟶ functorSimplicialSet I spaces.{u})
    (hq : IsProductDiagram q) : IsProductDiagram (q ≫ spaceColimitFunctor I) := by
  let : (functorSimplicialSet I spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : Finite (Discrete A) := Finite.of_equiv A discreteEquiv.symm
  have hA : Small.{u} (Discrete A) := Countable.toSmall _
  let : FunctorToTypes.Small.{u} (nerve (Discrete A)) :=
    @small_nerve_of_thin (Discrete A) _ _ hA
  refine isProductDiagram_colimitConeApex_of_sifted hv hd (isColimitDiagram_spaceColimitCone I) q
    fun v ↦ ?_
  have h := (column_index (spaceColimitCone I) v).symm.trans (universalColimitColumn_base v)
  refine (congrArg (fun f ↦ IsLimitDiagram (q ≫ f)) h).mpr ?_
  exact isLimitDiagram_evalAtVertex_spaceFamily hq v

end

end HigherToposTheory
