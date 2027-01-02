module

public import HigherToposTheory.Chapter4.CovariantOvercategoryBaseChange
public import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter4.PointedMappingFibration
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import LeanFormalizations.Quasicategories.PointOvercategoryFinal

/-!
# Covariant equivalences between smooth maps

[HTT Proposition 4.1.2.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=253)
(April 2017, pp. 235–236) detects covariant equivalences between smooth maps
on the weak homotopy types of the strict fibers over vertices.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private theorem geometric_of_covariant {S : SSet.{u}} {P Q : Over S}
    (f : P ⟶ Q) (hf : covariantHEquivalences S f) :
    simplicialGeometricWeakEquivalences f.left := by
  let G := factorizationData leftAnodyneExtensions leftFibrations Q.hom
  let j : Q ⟶ Over.mk G.p := Over.homMk G.i G.fac
  have hj := covariantHEquivalences_of_isLeftAnodyne j
    ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 G.hi)
  exact simplicialGeometricWeakEquivalences.of_postcomp _ j.left
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (leftAnodyneExtensions_le_anodyneExtensions _ G.hi))
    (simplicialGeometricWeakEquivalences_of_covariantHEquivalences_of_leftFibration
      (f ≫ j) G.hp (covariantHEquivalences_comp hf hj))

private theorem geometric_vertexFiber_of_covariant_of_smooth {C : SSet.{u}} [C.Quasicategory]
    {P Q : Over C} (f : P ⟶ Q) (hP : IsSmooth P.hom) (hQ : IsSmooth Q.hom)
    (hf : covariantHEquivalences C f) (c : C _⦋0⦌) :
    simplicialGeometricWeakEquivalences ((Over.pullback (SSet.const c : Δ[0] ⟶ C)).map f).left := by
  let v : (Δ[0] : SSet.{u}) ⟶ C := SSet.const c
  let t := simplicialOvercategoryProjection v
  let e := actualPointOvercategoryIdentity c
  have he : e ≫ t = v := actualPointOvercategoryIdentity_projection c
  let B := Over.pullback t
  let E := Over.pullback e
  have he' : IsRightAnodyne e := by
    let i := simplicialOvercategoryIsoShared v
    have hi : e ≫ i.hom = SSet.const (pointOvercategoryIdentity c) :=
      actualPointOvercategoryIdentity_shared c
    let a : Arrow.mk e ≅ Arrow.mk (SSet.const (pointOvercategoryIdentity c)) :=
      Arrow.isoMk (Iso.refl _) i (by simpa using hi.symm)
    have h := (isRightAnodyne_iff_rightAnodyneExtensions _).2
      (isFinal_pointOvercategoryIdentity c).rightAnodyneExtensions_point
    exact fun _ _ p hp ↦ (HasLiftingProperty.iff_of_arrow_iso_left a p).2 (h p hp)
  have hComparison (Z : Over C) (hZ : IsSmooth Z.hom) :
      simplicialGeometricWeakEquivalences (pullback.fst (B.obj Z).hom e) := by
    have hs : IsSmooth (B.obj Z).hom := hZ.of_isPullback (IsPullback.of_hasPullback Z.hom t)
    exact simplicialGeometricWeakEquivalences_of_isCofinal
      (IsCofinal.of_isPullback_isSmooth (IsPullback.of_hasPullback (B.obj Z).hom e).flip
        (isCofinal_of_isRightAnodyne he') hs)
  have hf' : simplicialGeometricWeakEquivalences (B.map f).left :=
    geometric_of_covariant (B.map f) (covariantHEquivalences_pullback_overcategoryProjection c f hf)
  have hComp : simplicialGeometricWeakEquivalences (E.map (B.map f)).left := by
    apply simplicialGeometricWeakEquivalences.of_postcomp _ (pullback.fst (B.obj Q).hom e)
      (hComparison Q hQ)
    rw [show (E.map (B.map f)).left ≫ pullback.fst (B.obj Q).hom e =
        pullback.fst (B.obj P).hom e ≫ (B.map f).left by
      simp [E, Over.pullback_map_left]]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ (hComparison P hP) hf'
  change simplicialGeometricWeakEquivalences ((Over.pullback v).map f).left
  rw [← he]
  let F := Over.pullback (e ≫ t) ⋙ Over.forget (Δ[0] : SSet.{u})
  let J := B ⋙ E ⋙ Over.forget (Δ[0] : SSet.{u})
  let i : F ≅ J := Functor.isoWhiskerRight (Over.pullbackComp e t) _
  change simplicialGeometricWeakEquivalences (F.map f)
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso (F.map f) (i.hom.app Q),
    i.hom.naturality, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  exact hComp

private theorem rlp_of_leftFibration_of_geometric_vertexFibers {C : SSet.{u}}
    {P Q : Over C} (f : P ⟶ Q) (hq : leftFibrations Q.hom) (hf : leftFibrations f.left)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ C,
      simplicialGeometricWeakEquivalences ((Over.pullback v).map f).left) :
    (monomorphisms SSet.{u}).rlp f.left := by
  have hp : leftFibrations P.hom := f.w ▸ leftFibrations.comp_mem _ _ hf hq
  apply rlp_monomorphisms_of_leftFibrations_of_trivial_vertexFibers _ hf
  intro y
  let v := y ≫ Q.hom
  let m := ((Over.pullback v).map f).left
  let yv := pullback.lift y (𝟙 _) (by simp [v] : y ≫ Q.hom = 𝟙 _ ≫ v)
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : ((Over.pullback v).obj P).left.KanComplex := kanComplex_pullback_of_leftFibrations _ hp v
  let : ((Over.pullback v).obj Q).left.KanComplex := kanComplex_pullback_of_leftFibrations _ hq v
  have square : IsPullback (pullback.fst P.hom v) m f.left (pullback.fst Q.hom v) :=
    isPullback_baseChangeMap f.w v
  let : Fibration m := fibration_of_leftFibrations_of_kanComplex _
    (leftFibrations.of_isPullback square hf)
  have hm := rlp_monomorphisms_of_simplicialGeometricWeakEquivalences m (h v)
  have fiberSquare : IsPullback (pullback.fst m yv ≫ pullback.fst P.hom v)
      (pullback.snd m yv) f.left y := by
    simpa [yv] using (IsPullback.of_hasPullback m yv).paste_horiz square
  let e := fiberSquare.isoPullback
  let point := stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso terminalIsTerminal
  have eq : terminal.from (pullback f.left y) = e.inv ≫ pullback.snd m yv ≫ point.hom :=
    terminalIsTerminal.hom_ext _ _
  rw [eq]
  let M := (monomorphisms SSet.{u}).rlp
  exact M.comp_mem _ _ (M.of_isIso _)
    (M.comp_mem _ _ (M.of_isPullback (IsPullback.of_hasPullback m yv) hm) (M.of_isIso _))

/-- **HTT Proposition 4.1.2.18.** A map between smooth maps over a
quasicategory is a covariant equivalence exactly when its maps of strict
vertex fibers are geometric weak equivalences. -/
theorem covariantHEquivalences_iff_geometric_vertexFibers_of_smooth {C : SSet.{u}}
    [C.Quasicategory] {P Q : Over C} (f : P ⟶ Q) (hP : IsSmooth P.hom) (hQ : IsSmooth Q.hom) :
    covariantHEquivalences C f ↔ ∀ c : C _⦋0⦌,
      simplicialGeometricWeakEquivalences ((Over.pullback (SSet.const c : Δ[0] ⟶ C)).map f).left := by
  refine ⟨geometric_vertexFiber_of_covariant_of_smooth f hP hQ, fun hf ↦ ?_⟩
  let G := factorizationData leftAnodyneExtensions leftFibrations Q.hom
  let Q' := Over.mk G.p
  let j : Q ⟶ Q' := Over.homMk G.i G.fac
  let F := factorizationData leftAnodyneExtensions leftFibrations (f.left ≫ j.left)
  let P' := Over.mk (F.p ≫ Q'.hom)
  let i : P ⟶ P' := Over.homMk F.i (by
    change F.i ≫ F.p ≫ Q'.hom = P.hom
    rw [← Category.assoc, F.fac, Category.assoc, j.w, f.w])
  let g : P' ⟶ Q' := Over.homMk F.p rfl
  have fac : i ≫ g = f ≫ j := Over.OverMorphism.ext F.fac
  have hi := covariantHEquivalences_of_isLeftAnodyne i
    ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 F.hi)
  have hj := covariantHEquivalences_of_isLeftAnodyne j
    ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 G.hi)
  have hQ' : IsSmooth Q'.hom := isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 G.hp)
  have hP' : IsSmooth P'.hom := isSmooth_of_isLeftFibration
    ((isLeftFibration_iff_leftFibrations _).2 (leftFibrations.comp_mem _ _ F.hp G.hp))
  have hg : (monomorphisms SSet.{u}).rlp g.left := by
    apply rlp_of_leftFibration_of_geometric_vertexFibers g G.hp F.hp
    intro v
    let c := SSet.yonedaEquiv v
    have hv : v = SSet.const c :=
      (SSet.yonedaEquiv.symm_apply_apply v).symm.trans (SSet.yonedaEquiv_symm_zero c)
    rw [hv]
    let B := Over.pullback (SSet.const c : Δ[0] ⟶ C) ⋙ Over.forget Δ[0]
    change simplicialGeometricWeakEquivalences (B.map g)
    apply simplicialGeometricWeakEquivalences.of_precomp (B.map i) _
      (geometric_vertexFiber_of_covariant_of_smooth i hP hP' hi c)
    rw [← B.map_comp, fac, B.map_comp]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ (hf c)
      (geometric_vertexFiber_of_covariant_of_smooth j hQ hQ' hj c)
  apply covariantHEquivalences_of_postcomp hj
  rw [← fac]
  exact covariantHEquivalences_comp hi (covariantHEquivalences_of_rlp_monomorphisms g hg)

section ProductProjectionRestriction

open CartesianMonoidalCategory MonoidalCategory

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a left fibration over a product along a map in the second factor gives a smooth
map to the first factor, using the original slice pullback and projection. -/
theorem isSmooth_productProjectionRestriction {E S D : SSet.{u}} {p : E ⟶ S ⊗ D}
    (hp : leftFibrations p) (J : Over D) :
    IsSmooth ((Over.pullback (p ≫ snd S D) ⋙ Over.map (p ≫ fst S D)).obj J).hom := by
  let d := p ≫ snd S D
  let Z := pullback J.hom d
  let w : Z ⟶ S ⊗ J.left := lift (pullback.snd J.hom d ≫ p ≫ fst S D) (pullback.fst J.hom d)
  have hBottom : IsPullback (snd S J.left) (S ◁ J.hom) J.hom (snd S D) := by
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
  have hOuter : IsPullback (pullback.snd J.hom d) (w ≫ snd S J.left) (p ≫ snd S D) J.hom := by
    simpa [w, d] using (IsPullback.of_hasPullback J.hom d).flip
  have hw : IsPullback (pullback.snd J.hom d) w p (S ◁ J.hom) :=
    hOuter.of_bot (by
      apply CartesianMonoidalCategory.hom_ext
      · simp [w]
      · simp [w, d, pullback.condition]) hBottom.flip
  have hl := leftFibrations.of_isPullback hw hp
  change IsSmooth (pullback.snd J.hom d ≫ p ≫ fst S D)
  rw [← lift_fst (pullback.snd J.hom d ≫ p ≫ fst S D) (pullback.fst J.hom d)]
  exact (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hl)).comp
    (isSmooth_fst _ _)

/-- Restriction to a chosen vertex of the second factor is the original pullback along its
column in the product. -/
theorem isPullback_productProjectionRestriction_column {E S D : SSet.{u}} (p : E ⟶ S ⊗ D)
    (j : (Δ[0] : SSet.{u}) ⟶ D) :
    IsPullback (pullback.snd j (p ≫ snd S D))
      ((Over.pullback (p ≫ snd S D) ⋙ Over.map (p ≫ fst S D)).obj (Over.mk j)).hom
      p (lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S ≫ j)) := by
  have bottom : IsPullback (lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S ≫ j))
      (stdSimplex.isTerminalObj₀.from S) (snd S D) j := by
    apply IsPullback.mk' (by simp)
    · intro Z f g hf _
      simpa using congrArg (· ≫ fst S D) hf
    · intro Z f g w
      refine ⟨f ≫ fst S D, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, lift_snd]
        calc
          _ = (f ≫ fst S D ≫ stdSimplex.isTerminalObj₀.from S) ≫ j := by
            simp only [Category.assoc]
          _ = g ≫ j := congrArg (· ≫ j) (stdSimplex.isTerminalObj₀.hom_ext _ _)
          _ = _ := w.symm
  have outer : IsPullback (pullback.snd j (p ≫ snd S D))
      (((Over.pullback (p ≫ snd S D) ⋙ Over.map (p ≫ fst S D)).obj (Over.mk j)).hom ≫
        stdSimplex.isTerminalObj₀.from S) (p ≫ snd S D) j := by
    have h : ((Over.pullback (p ≫ snd S D) ⋙ Over.map (p ≫ fst S D)).obj (Over.mk j)).hom ≫
        stdSimplex.isTerminalObj₀.from S = pullback.fst j (p ≫ snd S D) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h]
    exact (IsPullback.of_hasPullback j (p ≫ snd S D)).flip
  refine outer.of_bot ?_ bottom
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, lift_snd, ← pullback.condition]
    rw [← Category.assoc]
    congr 1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _

end ProductProjectionRestriction

end

end HigherToposTheory
