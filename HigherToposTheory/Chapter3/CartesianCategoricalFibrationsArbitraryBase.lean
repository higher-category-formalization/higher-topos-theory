module

public import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
public import HigherToposTheory.Chapter3.CartesianStrongInverse
public import HigherToposTheory.Chapter3.MarkedSliceAdjunctions
public import HigherToposTheory.Chapter3.SharpMappingFibration
public import HigherToposTheory.Chapter2.InnerAnodyneRightFibrationExtension
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
public import HigherToposTheory.Chapter3.MarkedAnodyneLeftBaseChange
public import HigherToposTheory.Chapter3.CartesianInnerAnodynePullbacks
public import HigherToposTheory.Chapter3.CartesianEquivalenceCharacterization
import HigherToposTheory.Chapter3.MarkedCartesianBaseChange
import HigherToposTheory.Chapter3.MarkedAnodyneReplacement
import HigherToposTheory.Chapter3.TerminalCartesianHomotopyInverse
import LeanFormalizations.Quasicategories.QuasicategoryReplacement

/-!
# Cartesian fibrations over arbitrary simplicial bases

[HTT Proposition 3.3.1.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=227)
(April 9, 2017, printed p. 209). A marked anodyne replacement over an inner anodyne
quasicategory extension gives a comparison over the original base. Paired
left-fibration tests identify its strict vertex fibers using marked pullbacks.
A strong left inverse of that comparison corrects lifts through the
categorical fibration on the replacement.

The vertex comparison follows the dual argument of
[Hebestreit–Heuts–Ruit, Proposition 5.16](https://arxiv.org/pdf/2111.00069#page=32).
-/

public section

section

open CategoryTheory Limits MonoidalCategory SSet MorphismProperty HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory
namespace MarkedSSet

variable {S : SSet.{u}} {A B E : MarkedSSetOver S}

private theorem vertex_precomp (i : A ⟶ B) (f : B ⟶ E) :
    flatMapOverVertexEquiv B E f ≫ flatMapOverPrecomp i E =
      flatMapOverVertexEquiv A E (i ≫ f) := by
  apply (flatMapOverEquiv (Δ[0] : SSet.{u}) A E).injective
  apply Subtype.ext
  rw [flatMapOverEquiv_comp_precomp, flatMapOverEquiv_vertex, flatMapOverEquiv_vertex,
    CartesianMonoidalCategory.whiskerLeft_snd_assoc, Over.comp_left]

private theorem exists_extend_of_stronglyHomotopic (i : A ⟶ B) (hi : cofibrations i.left)
    (hE : markedAnodyne.rlp E.hom) (a : A ⟶ E) (b : B ⟶ E)
    (h : StronglyHomotopic (i ≫ b) a) : ∃ d : B ⟶ E, i ≫ d = a := by
  obtain ⟨k, h₀, h₁⟩ := (stronglyHomotopic_iff_coherentIso (i ≫ b) a).1 h
  let : coherentIso.{u}.KanComplex := (isFibrant_iff _).2
    ((SSet.modelCategoryQuillen.fibration_iff _).2
      (fun _ _ j hj ↦ coherentIso.rlp_terminal_from j (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj)))
  have restriction {K : SSet.{u}} [K.KanComplex] {D : MarkedSSetOver S}
      (g : K ⟶ (flatMapOver D E : SSet.{u})) :
      Subcomplex.range g ≤ sharpMapOver D E := by
    rw [sharpMapOver_eq_equivalenceCore D hE]
    exact range_le_equivalenceCore_of_kanComplex g
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let s := Subcomplex.lift (flatMapOverVertexEquiv B E b)
    (restriction (flatMapOverVertexEquiv B E b))
  let t := Subcomplex.lift k (restriction k)
  let q := sharpMapOverPrecomp i E
  have sq : CommSq s coherentIso.sourceInclusion q t := ⟨by
    apply (cancel_mono (sharpMapOver A E).ι).1
    rw [Category.assoc, sharpMapOverPrecomp_ι, ← Category.assoc,
      Subcomplex.lift_ι, Category.assoc, Subcomplex.lift_ι,
      vertex_precomp, coherentIso.sourceInclusion_eq_const, h₀]⟩
  let : Fibration q := fibration_sharpMapOverPrecomp i hi hE
  have lift := leftAnodyneExtensions_le_anodyneExtensions _ leftAnodyneExtensions_coherentSource.{u}
    _ ((SSet.modelCategoryQuillen.fibration_iff q).1 inferInstance)
  obtain ⟨l⟩ := (lift.sq_hasLift sq).exists_lift
  let d := (flatMapOverVertexEquiv B E).symm
    (SSet.const coherentIso.x₁ ≫ l.l ≫ (sharpMapOver B E).ι)
  refine ⟨d, (flatMapOverVertexEquiv A E).injective ?_⟩
  rw [← vertex_precomp]
  dsimp only [d]
  rw [Equiv.apply_symm_apply, Category.assoc, Category.assoc, ← sharpMapOverPrecomp_ι,
    ← Category.assoc l.l, l.fac_right, Subcomplex.lift_ι, h₁]

/-- A strong left inverse to a comparison with a categorical fibration gives categorical lifts
for the source Cartesian fibration, by extending the homotopy of lifts. -/
theorem categoricalFibrations_of_strongLeftInverse
    {X Y : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} (hp : IsCartesianFibration p)
    (hq : IsCartesianFibration q) (hqCat : categoricalFibrations q)
    {f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q}
    {r : MarkedSSetOver.mk (natural q hq) q ⟶ MarkedSSetOver.mk (natural p hp) p}
    (hLeft : StronglyHomotopic (f ≫ r) (𝟙 _)) : categoricalFibrations p := by
  intro U V i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  let E := MarkedSSetOver.mk (natural p hp) p
  let G := MarkedSSetOver.mk (natural q hq) q
  let Uo : Over S := Over.mk (i ≫ b)
  let Vo : Over S := Over.mk b
  let I : Uo ⟶ Vo := Over.homMk i rfl
  let M := (flatOver S).map I
  let a' : (flatOver S).obj Uo ⟶ E :=
    Over.homMk ((flatAdjunction.homEquiv U E.left).symm a)
      (hom_ext (show a ≫ p = i ≫ b from sq.w))
  let f₀ : X ⟶ Y := f.left.hom
  have hf₀ : f₀ ≫ q = p := congrArg Hom.hom (Over.w f)
  have sqQ : CommSq (a ≫ f₀) i q b :=
    ⟨(Category.assoc _ _ _).trans ((congrArg (a ≫ ·) hf₀).trans sq.w)⟩
  obtain ⟨l⟩ := ((hqCat i hi).sq_hasLift sqQ).exists_lift
  let b' : (flatOver S).obj Vo ⟶ G :=
    Over.homMk ((flatAdjunction.homEquiv V G.left).symm l.l)
      (hom_ext (show l.l ≫ q = b from l.fac_right))
  have hComp : M ≫ b' = a' ≫ f := by
    apply Over.OverMorphism.ext
    apply hom_ext
    exact l.fac_left
  have hHomotopy : StronglyHomotopic (M ≫ (b' ≫ r)) a' := by
    obtain ⟨k, h₀, h₁⟩ := (stronglyHomotopic_iff_coherentIso _ _).1 hLeft
    apply (stronglyHomotopic_iff_coherentIso _ _).2
    refine ⟨k ≫ flatMapOverPrecomp a' E, ?_, ?_⟩
    · rw [← Category.assoc, h₀, vertex_precomp, ← Category.assoc, ← hComp, Category.assoc]
    · rw [← Category.assoc, h₁, vertex_precomp, Category.comp_id]
  have hMono : Mono i := hi.1
  have hM : cofibrations M.left := (cofibrations_iff _).2 hMono
  obtain ⟨d, hd⟩ := exists_extend_of_stronglyHomotopic M hM
    (rlp_markedAnodyne_naturalHom hp) a' (b' ≫ r) hHomotopy
  exact CommSq.HasLift.mk'
    ⟨d.left.hom, congrArg (fun k ↦ k.left.hom) hd, congrArg Hom.hom (Over.w d)⟩

end MarkedSSet

end HigherToposTheory

end

section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

set_option backward.isDefEq.respectTransparency false

namespace HigherToposTheory.MarkedSSet

private theorem absoluteEquivalences_pointPullbackMap
    {S T : SSet.{u}} {i : S ⟶ T} (hi : innerAnodyneExtensions i)
    {X Y FX FY : MarkedSSet.{u}} {p : X ⟶ sharp.obj S} {q : Y ⟶ sharp.obj T}
    (hp : markedAnodyne.rlp p) (hq : markedAnodyne.rlp q)
    {u : X ⟶ Y} (hu : markedAnodyne u) (h : u ≫ q = p ≫ sharp.map i)
    (a : (Δ[0] : SSet.{u}) ⟶ S)
    {x : FX ⟶ X} {xP : FX ⟶ sharp.obj (Δ[0] : SSet.{u})}
    {y : FY ⟶ Y} {yP : FY ⟶ sharp.obj (Δ[0] : SSet.{u})}
    (sX : IsPullback x xP p (sharp.map a)) (sY : IsPullback y yP q (sharp.map (a ≫ i)))
    {t : FX ⟶ FY} (htX : t ≫ y = x ≫ u) (htP : t ≫ yP = xP) :
    absoluteCartesianEquivalences t := by
  obtain ⟨D, R, d, r, m, v, -, hr, pbD, hv, hw, hd⟩ :=
    exists_leftFibrationVertexPair_of_innerAnodyne hi a
  let vM := sharp.map v
  let wM := sharp.map (v ≫ m)
  let dM := sharp.map d
  let rM := sharp.map r
  let mM := sharp.map m
  let iM := sharp.map i
  have hvd : vM ≫ dM = sharp.map a := by rw [← sharp.map_comp, hd]
  have hwr : wM ≫ rM = sharp.map (a ≫ i) := by
    rw [← sharp.map_comp]
    congr 1
    rw [Category.assoc, pbD.w, ← Category.assoc, hd]
  let Bx := pullback (u ≫ q) rM
  let By := pullback q rM
  let betaX : Bx ⟶ X := pullback.fst (u ≫ q) rM
  let gammaX : Bx ⟶ sharp.obj R := pullback.snd (u ≫ q) rM
  let betaY : By ⟶ Y := pullback.fst q rM
  let gammaY : By ⟶ sharp.obj R := pullback.snd q rM
  let pbM := pbD.map sharp
  have hD : gammaX ≫ rM = (betaX ≫ p) ≫ iM := by
    rw [Category.assoc, ← h]
    exact pullback.condition.symm
  let dX := pbM.lift gammaX (betaX ≫ p) hD
  have dXm : dX ≫ mM = gammaX := pbM.lift_fst _ _ _
  have dXd : dX ≫ dM = betaX ≫ p := pbM.lift_snd _ _ _
  have outer : IsPullback (dX ≫ mM) betaX rM (p ≫ iM) := by
    rw [dXm, ← h]
    exact (IsPullback.of_hasPullback (u ≫ q) rM).flip
  have sBX : IsPullback dX betaX dM p := outer.of_right dXd pbM
  have hpBX : markedAnodyne.rlp dX := markedAnodyne.rlp.of_isPullback sBX.flip hp
  let front := (baseChangeTotal (sharp.map r)).map
    (Over.homMk u : Over.mk (u ≫ q) ⟶ Over.mk q)
  have hFront : absoluteCartesianEquivalences front :=
    (absoluteEquivalence_baseChangeTotal_sharp_leftFibration r hr hu q).1
  have hDx : (xP ≫ vM) ≫ dM = x ≫ p := by
    rw [Category.assoc, hvd, sX.w]
  let left := sBX.lift (xP ≫ vM) x hDx
  let sBY := IsPullback.of_hasPullback q rM
  have hYq : y ≫ q = (yP ≫ wM) ≫ rM := by
    rw [Category.assoc, hwr, sY.w]
  let right := sBY.lift y (yP ≫ wM) hYq
  have hlb : left ≫ betaX = x := sBX.lift_snd _ _ _
  have hld : left ≫ dX = xP ≫ vM := sBX.lift_fst _ _ _
  have hlr : left ≫ gammaX = xP ≫ wM := by
    rw [← dXm, ← Category.assoc, hld, Category.assoc, ← sharp.map_comp]
  have hrb : right ≫ betaY = y := sBY.lift_fst _ _ _
  have hrr : right ≫ gammaY = yP ≫ wM := sBY.lift_snd _ _ _
  have leftPB : IsPullback xP left vM dX := by
    apply IsPullback.flip
    apply IsPullback.of_right _ hld sBX.flip
    rw [hlb, hvd]
    exact sX
  have rightPB : IsPullback yP right wM gammaY := by
    apply IsPullback.flip
    apply IsPullback.of_right _ hrr sBY
    rw [hrb, hwr]
    exact sY
  have hLeft := absoluteEquivalences_of_pullback_sharp_leftAnodyne hv hpBX leftPB
  have hRight := absoluteEquivalences_of_pullback_sharp_leftAnodyne hw
    (markedAnodyne.rlp.of_isPullback sBY hq) rightPB
  have comm : t ≫ right = left ≫ front := by
    have hf₁ : front ≫ betaY = betaX ≫ u := pullback.lift_fst _ _ _
    have hf₂ : front ≫ gammaY = gammaX := pullback.lift_snd _ _ _
    apply sBY.hom_ext
    · rw [Category.assoc, hrb, Category.assoc, hf₁, ← Category.assoc, hlb, htX]
    · rw [Category.assoc, hrr, ← Category.assoc, htP, Category.assoc, hf₂, hlr]
  let W := absoluteCartesianEquivalences
  exact W.of_postcomp t right hRight (comm.symm ▸ W.comp_mem _ _ hLeft hFront)

private theorem categoricalEquivalences_of_absolute_naturalPoint
    {X Y : SSet.{u}} {p : X ⟶ (Δ[0] : SSet.{u})} {q : Y ⟶ (Δ[0] : SSet.{u})}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q)
    (hf : absoluteCartesianEquivalences f.left) :
    SimplicialMap.IsCategoricalEquivalence f.left.hom := by
  let A := MarkedSSetOver.mk (natural p hp) p
  let B := MarkedSSetOver.mk (natural q hq) q
  let eA : overPointFunctor.obj A.left ≅ A := Over.isoMk (Iso.refl _) (isTerminalSharpPoint.hom_ext _ _)
  let eB : overPointFunctor.obj B.left ≅ B := Over.isoMk (Iso.refl _) (isTerminalSharpPoint.hom_ext _ _)
  have comm : (overPointFunctor.map f.left) ≫ eB.hom = eA.hom ≫ f :=
    Over.OverMorphism.ext (by
      change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
      rw [Category.comp_id, Category.id_comp])
  let W := cartesianEquivalences (Δ[0] : SSet.{u})
  have hF : W f := W.of_precomp eA.hom f (isCartesianEquivalence_of_isIso _)
    (comm ▸ W.comp_mem _ _ hf (isCartesianEquivalence_of_isIso _))
  let w : f.left.hom ≫ q = p := congrArg Hom.hom (Over.w f)
  let a := 𝟙 (Δ[0] : SSet.{u})
  have hFib : ∀ s : (Δ[0] : SSet.{u}) ⟶ Δ[0],
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap w s) :=
    ((cartesianEquivalence_tfae hp hq f).out 1 3).1 hF
  have hv := hFib a
  have hX := SimplicialMap.IsCategoricalEquivalence.of_isIso (pullback.fst p a)
  have hY := SimplicialMap.IsCategoricalEquivalence.of_isIso (pullback.fst q a)
  apply hX.of_precomp
  exact (baseChangeMap_fst w a) ▸ hv.comp hY

private theorem exists_comparison_of_cartesian_map_over_innerAnodyne
    {X Y S T : SSet.{u}} {i : S ⟶ T} [T.Quasicategory] (hi : innerAnodyneExtensions i)
    {p : X ⟶ S} {q : Y ⟶ T} (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (u : natural p hp ⟶ natural q hq) (hu : markedAnodyne u)
    (h : u ≫ naturalHom q hq = naturalHom p hp ≫ sharp.map i) :
    ∃ (hqS : IsCartesianFibration (pullback.snd q i))
      (f : MarkedSSetOver.mk (natural p hp) p ⟶
        MarkedSSetOver.mk (natural (pullback.snd q i) hqS) (pullback.snd q i)),
      ∀ a : (Δ[0] : SSet.{u}) ⟶ S, SimplicialMap.IsCategoricalEquivalence
        (baseChangeMap (r := f.left.hom) (congrArg Hom.hom (Over.w f)) a) := by
  let s0 := IsPullback.of_hasPullback q i
  let qS := pullback.snd q i
  let hqS := isCartesianFibration_of_isPullback s0 hq
  let sM := isPullback_naturalHom_of_isPullback s0 hq
  let f₀ := sM.lift u (naturalHom p hp) h
  let f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural qS hqS) qS :=
    Over.homMk f₀ (sM.lift_snd _ _ _)
  have hF : f.left ≫ naturalBaseChangeMap s0 hq = u := sM.lift_fst _ _ _
  have hFib (a : (Δ[0] : SSet.{u}) ⟶ S) :
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap (r := f.left.hom)
        (congrArg Hom.hom (Over.w f)) a) := by
    let pbX := IsPullback.of_hasPullback p a
    let pbY := (IsPullback.of_hasPullback qS a).paste_horiz s0
    let px := pullback.snd p a
    let py := pullback.snd qS a
    let hpx := isCartesianFibration_of_isPullback pbX hp
    let hpy := isCartesianFibration_of_isPullback pbY hq
    let sx := isPullback_naturalHom_of_isPullback pbX hp
    let sy := isPullback_naturalHom_of_isPullback pbY hq
    have ht : (naturalBaseChangeMap pbX hp ≫ u) ≫ naturalHom q hq =
        naturalHom px hpx ≫ sharp.map (a ≫ i) := by
      rw [Category.assoc, h, ← Category.assoc, sx.w, Category.assoc, ← sharp.map_comp]
    let t := sy.lift (naturalBaseChangeMap pbX hp ≫ u) (naturalHom px hpx) ht
    have htX := sy.lift_fst _ _ ht
    have htP := sy.lift_snd _ _ ht
    have hPoint := absoluteEquivalences_pointPullbackMap hi
      (rlp_markedAnodyne_naturalHom hp) (rlp_markedAnodyne_naturalHom hq)
      hu h a sx sy htX htP
    have hUnd : t.hom = baseChangeMap (r := f.left.hom) (congrArg Hom.hom (Over.w f)) a := by
      apply pbY.hom_ext
      · have ht' := congrArg Hom.hom htX
        change t.hom ≫ (pullback.fst qS a ≫ pullback.fst q i) =
          pullback.fst p a ≫ u.hom at ht'
        have hf₁ := baseChangeMap_fst (congrArg Hom.hom (Over.w f)) a
        have hf₂ : f.left.hom ≫ pullback.fst q i = u.hom := congrArg Hom.hom hF
        rw [ht']
        exact (congrArg (· ≫ pullback.fst q i) hf₁).trans
          ((Category.assoc _ _ _).trans (congrArg (pullback.fst p a ≫ ·) hf₂)) |>.symm
      · exact (congrArg Hom.hom htP).trans (baseChangeMap_snd _ _).symm
    rw [← hUnd]
    exact categoricalEquivalences_of_absolute_naturalPoint hpx hpy (Over.homMk t htP) hPoint
  exact ⟨hqS, f, hFib⟩

end HigherToposTheory.MarkedSSet

namespace HigherToposTheory

open MarkedSSet

/-- Along an inner-anodyne inclusion into a quasicategory, a Cartesian fibration admits an
extension with a naturally marked comparison inducing equivalences on all strict vertex fibers. -/
theorem IsCartesianFibration.exists_extension_of_innerAnodyne
    {X S T : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) {i : S ⟶ T}
    [T.Quasicategory] (hi : innerAnodyneExtensions i) :
    ∃ (Y : SSet.{u}) (q : Y ⟶ T) (_ : IsCartesianFibration q)
      (hqS : IsCartesianFibration (pullback.snd q i))
      (f : MarkedSSetOver.mk (natural p hp) p ⟶
        MarkedSSetOver.mk (natural (pullback.snd q i) hqS) (pullback.snd q i)),
      ∀ a : (Δ[0] : SSet.{u}) ⟶ S, SimplicialMap.IsCategoricalEquivalence
        (baseChangeMap (r := f.left.hom) (congrArg Hom.hom (Over.w f)) a) := by
  let pT := naturalHom p hp ≫ sharp.map i
  let P := Over.mk pT
  let Q := (markedAnodyneReplacement T).obj P
  let q := Q.hom.hom
  obtain ⟨hq, hM⟩ := markedAnodyneReplacement_exists_eq_natural P
  let e : Q.left ≅ natural q hq := eqToIso hM
  let j := ((markedAnodyneReplacementUnit T).app P).left
  let u := j ≫ e.hom
  have he : e.hom ≫ naturalHom q hq = Q.hom := by
    apply MarkedSSet.hom_ext
    have heh : forget.map e.hom = 𝟙 _ := by
      change forget.map (eqToHom hM) = _
      rw [eqToHom_map]
      rfl
    change forget.map e.hom ≫ q = q
    rw [heh, Category.id_comp]
  have hU : markedAnodyne u := markedAnodyne.comp_mem _ _
    (markedAnodyneReplacementUnit_markedAnodyne P) (markedAnodyne.of_isIso e.hom)
  have h : u ≫ naturalHom q hq = pT := by
    rw [Category.assoc, he]
    exact Over.w ((markedAnodyneReplacementUnit T).app P)
  obtain ⟨hqS, f, hFib⟩ := exists_comparison_of_cartesian_map_over_innerAnodyne hi hp hq u hU h
  exact ⟨_, q, hq, hqS, f, hFib⟩

/-- **HTT Proposition 3.3.1.7.** A Cartesian fibration is a categorical fibration over its
original simplicial base. -/
theorem IsCartesianFibration.categoricalFibrations_of_arbitrary_base
    {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) :
    SSet.categoricalFibrations p := by
  let i := quasicategoryReplacementUnit.app S
  obtain ⟨Y, q, hq, hqS, f, hFib⟩ := hp.exists_extension_of_innerAnodyne
    (innerAnodyneExtensions_quasicategoryReplacementUnit S)
  obtain ⟨r, hr, _⟩ := exists_strongInverse_of_vertexFibers hp hqS f hFib
  exact categoricalFibrations_of_strongLeftInverse hp hqS
    (SSet.categoricalFibrations.of_isPullback (IsPullback.of_hasPullback q i)
      hq.categoricalFibrations) hr

end HigherToposTheory

end
