module

public import Examples.ModTwoCochains
public import HigherToposTheory.Chapter4.ColimitSpaceTotalHomotopyType
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter4.LimitSectionNaturality
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.SmoothMaps
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# Parity of the mod 2 cohomology of a pushout of spaces

The parity of the total mod 2 cohomology (`Examples/ModTwoCochains.lean`) is invariant under weak
homotopy equivalences. So it is defined for the objects of the ∞-category of spaces
(`HasSpaceParity`). For a pushout of spaces `X ⟵ Z ⟶ Y` the parities of `X`, `Y`, `Z` add up to
the parity of the pushout (`hasSpaceParity_colimitConeApex`). The pushout is the total space of a
left fibration over the horn `Λ[2, 0]`. The preimages of its two edges cover this total space.
They are equivalent to `X` and `Y`, and they meet in the fibre `Z`.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ModTwoParity

noncomputable section

variable {S T : SSet.{u}}

/-- The parity of the cohomology is invariant under weak homotopy equivalences. -/
theorem hasCohomologyParity_iff_of_weakEquivalence {f : S ⟶ T}
    (hf : simplicialGeometricWeakEquivalences f) (a : ZMod 2) :
    HasCohomologyParity T a ↔ HasCohomologyParity S a := by
  let L := toKanHomotopyCategory.{u}
  let d := MorphismProperty.factorizationData (MorphismProperty.monomorphisms SSet.{u})
    trivialKanFibrations.{u} f
  have hi : Mono d.i := d.hi
  have hp : trivialKanFibrations d.p := d.hp
  have hpiso : IsIso (L.map d.p) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hp)
  have hfiso : IsIso (L.map d.i ≫ L.map d.p) := by
    rw [← L.map_comp, d.fac]
    exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hf
  have hiiso : IsIso (L.map d.i) := IsIso.of_isIso_comp_right _ (L.map d.p)
  have hlift : HasLiftingProperty (initial.to T) d.p := by
    have hp' : (MorphismProperty.monomorphisms SSet.{u}).rlp d.p := by
      rwa [SSet.rlp_monomorphisms]
    exact hp' _ (inferInstanceAs (Mono (initial.to T)))
  have sq : CommSq (initial.to d.Z) (initial.to T) d.p (𝟙 T) := ⟨initialIsInitial.hom_ext _ _⟩
  let s : T ⟶ d.Z := sq.lift
  have hs : s ≫ d.p = 𝟙 T := sq.fac_right
  have hsmono : Mono s := mono_of_mono_fac hs
  have hsiso : IsIso (L.map s) := by
    have : IsIso (L.map s ≫ L.map d.p) := by
      rw [← L.map_comp, hs]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (L.map d.p)
  have key {A B : SSet.{u}} (j : A ⟶ B) [Mono j] (hj : IsIso (L.map j)) : anodyneExtensions j :=
    (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).2 ⟨inferInstance,
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map j).2 hj⟩
  exact (hasCohomologyParity_iff_of_anodyne (key s hsiso) a).symm.trans
    (hasCohomologyParity_iff_of_anodyne (key d.i hiiso) a)

/-- The parity of the cohomology is invariant under isomorphisms. -/
theorem hasCohomologyParity_iff_of_iso (e : S ≅ T) (a : ZMod 2) :
    HasCohomologyParity T a ↔ HasCohomologyParity S a :=
  hasCohomologyParity_iff_of_weakEquivalence (f := e.hom)
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 inferInstance) a

/-- The parity of the cohomology depends only on the homotopy type of a Kan complex. -/
theorem hasCohomologyParity_iff_of_kanIso {X Y : KanHomotopyCategory.{u}} (e : X ≅ Y)
    (a : ZMod 2) : HasCohomologyParity Y.obj a ↔ HasCohomologyParity X.obj a := by
  obtain ⟨f, hf⟩ := Quot.exists_rep e.hom
  refine hasCohomologyParity_iff_of_weakEquivalence (f := f)
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse f).1 ?_)) a
  change KanHomotopyCategory.classOf f = e.hom at hf
  rw [hf]
  infer_instance

/-- The parity of the cohomology depends only on the weak homotopy type. -/
theorem hasCohomologyParity_iff_of_toKanIso
    (e : toKanHomotopyCategory.obj S ≅ toKanHomotopyCategory.obj T) (a : ZMod 2) :
    HasCohomologyParity T a ↔ HasCohomologyParity S a :=
  (hasCohomologyParity_iff_of_anodyne (anodyneExtensions_kanReplacementUnit T) a).symm.trans
    ((hasCohomologyParity_iff_of_kanIso e a).trans
      (hasCohomologyParity_iff_of_anodyne (anodyneExtensions_kanReplacementUnit S) a))

/-! ### Covers -/

private theorem range_sup_range_of_isPushout {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {i : B ⟶ D} {j : C ⟶ D} (sq : IsPushout f g i j) :
    Subcomplex.range i ⊔ Subcomplex.range j = ⊤ := by
  let R := Subcomplex.range i ⊔ Subcomplex.range j
  let s : D ⟶ R := sq.desc (Subcomplex.lift i le_sup_left) (Subcomplex.lift j le_sup_right)
    ((cancel_mono R.ι).1 sq.w)
  have hs : s ≫ R.ι = 𝟙 D := sq.hom_ext
    (by rw [sq.inl_desc_assoc, Subcomplex.lift_ι, Category.comp_id])
    (by rw [sq.inr_desc_assoc, Subcomplex.lift_ι, Category.comp_id])
  refine top_le_iff.1 fun n x _ ↦ ?_
  have h : (s ≫ R.ι).app n x = x := ConcreteCategory.congr_hom (congr_app hs n) x
  rw [← h]
  exact (s.app n x).property

private theorem range_inf_range_of_isPullback {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {i : B ⟶ D} {j : C ⟶ D} (sq : IsPullback f g i j) :
    Subcomplex.range i ⊓ Subcomplex.range j = Subcomplex.range (f ≫ i) := by
  apply le_antisymm
  · rintro n x ⟨⟨b, hb⟩, ⟨c, hc⟩⟩
    obtain ⟨a, ha, -⟩ := Types.exists_of_isPullback (sq.map ((evaluation _ _).obj n)) b c
      (hb.trans hc.symm)
    exact ⟨a, (congrArg (i.app n) ha).trans hb⟩
  · rintro n _ ⟨a, rfl⟩
    exact ⟨⟨f.app n a, rfl⟩, ⟨g.app n a, (ConcreteCategory.congr_hom (congr_app sq.w n) a).symm⟩⟩

private theorem hasCohomologyParity_preimage_range {E B A : SSet.{u}} {p : E ⟶ B}
    (hp : leftFibrations p) (i : A ⟶ B) [Mono i] {t : (Δ[0] : SSet.{u}) ⟶ A} (ht : IsCofinal t)
    {a : ZMod 2} (h : HasCohomologyParity (pullback p (t ≫ i)) a) :
    HasCohomologyParity ((Subcomplex.range i).preimage p : SSet.{u}) a := by
  have hp' : leftFibrations (pullback.snd p i) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p i) hp
  have h₁ : HasCohomologyParity (pullback (pullback.snd p i) t) a :=
    (hasCohomologyParity_iff_of_iso (pullbackLeftPullbackSndIso p i t) a).1 h
  have h₂ : HasCohomologyParity (pullback p i) a :=
    (hasCohomologyParity_iff_of_weakEquivalence
      (simplicialGeometricWeakEquivalences_of_isCofinal
        (IsCofinal.of_isPullback_isSmooth (IsPullback.of_hasPullback (pullback.snd p i) t).flip ht
          (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hp')))) a).2 h₁
  have hr : IsIso (Subcomplex.toRange i) := by
    have : Mono (Subcomplex.toRange i) := mono_of_mono_fac (Subcomplex.toRange_ι i)
    exact isIso_of_mono_of_epi _
  let e : pullback p i ≅ pullback p (Subcomplex.range i).ι :=
    asIso (pullback.map p i p (Subcomplex.range i).ι (𝟙 _) (Subcomplex.toRange i) (𝟙 _)
      (by simp) (by simp))
  exact (hasCohomologyParity_iff_of_iso
    (Subcomplex.preimageIsoPullback (Subcomplex.range i) p ≪≫ e.symm) a).1 h₂

/-- The parity of the total space of a left fibration over `Λ[2, 0]` is the sum of the parities of
its three fibres. -/
theorem hasCohomologyParity_of_horn {E : SSet.{u}} {p : E ⟶ Λ[2, 0]} (hp : leftFibrations p)
    {a b c : ZMod 2}
    (ha : HasCohomologyParity (pullback p (stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₁)) a)
    (hb : HasCohomologyParity (pullback p (stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₂)) b)
    (hc : HasCohomologyParity (pullback p (stdSimplex.δ (1 : Fin 2) ≫ horn₂₀.ι₀₁)) c) :
    HasCohomologyParity E (a + b + c) := by
  have sq := horn₂₀.isPushout.{u}
  have h₁ : Mono (horn₂₀.ι₀₁ : (Δ[1] : SSet.{u}) ⟶ _) :=
    mono_of_mono_fac (horn.ι_ι (0 : Fin 3) 2 (by simp))
  have h₂ : Mono (horn₂₀.ι₀₂ : (Δ[1] : SSet.{u}) ⟶ _) :=
    mono_of_mono_fac (horn.ι_ι (0 : Fin 3) 1 (by simp))
  have h₀ : Mono (stdSimplex.δ (1 : Fin 2) ≫ horn₂₀.ι₀₁ : (Δ[0] : SSet.{u}) ⟶ _) :=
    mono_comp _ _
  refine HasCohomologyParity.of_cover (A := (Subcomplex.range horn₂₀.ι₀₁).preimage p)
    (B := (Subcomplex.range horn₂₀.ι₀₂).preimage p) ?_
    (hasCohomologyParity_preimage_range hp _ isCofinal_terminalEndpoint ha)
    (hasCohomologyParity_preimage_range hp _ isCofinal_terminalEndpoint hb) ?_
  · exact congrArg (fun R : Subcomplex _ ↦ R.preimage p) (range_sup_range_of_isPushout sq)
  · have h := range_inf_range_of_isPullback (Adhesive.isPullback_of_isPushout_of_mono_left sq)
    have h' := hasCohomologyParity_preimage_range hp (stdSimplex.δ (1 : Fin 2) ≫ horn₂₀.ι₀₁)
      (isCofinal_of_isIso (𝟙 _)) (a := c) (by simpa only [Category.id_comp] using hc)
    rw [← h] at h'
    exact h'

/-! ### Spaces -/

/-- The total mod 2 cohomology of the space `y` has finite dimension, of parity `a`. -/
@[expose] def HasSpaceParity (y : spaces.{u} _⦋0⦌) (a : ZMod 2) : Prop :=
  HasCohomologyParity ((SSet.uliftFunctor.{u + 1, u}).obj (spaces.vertexEquiv y).obj) a

/-- Equivalent objects of `spaces` have the same parity. -/
theorem HasSpaceParity.of_iso {x y : spaces.{u} _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) {a : ZMod 2} (h : HasSpaceParity x a) :
    HasSpaceParity y a := by
  have h' := hasCohomologyParity_iff_of_kanIso (liftedSpacesTransport.mapIso e) a
  rw [liftedSpacesTransport_obj, liftedSpacesTransport_obj] at h'
  exact h'.2 h

private theorem HasSpaceParity.fiber {y : spaces.{u} _⦋0⦌} {a : ZMod 2} (h : HasSpaceParity y a) :
    HasCohomologyParity (pullback pointedSpacesProjection.{u} (yonedaEquiv.symm y)) a := by
  have h₁ : HasCohomologyParity (pointedSpaceFiber (spaces.ofKan (spaces.vertexEquiv y))) a :=
    (hasCohomologyParity_iff_of_weakEquivalence
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (liftedSpaceToPointedFiber_inverse (spaces.vertexEquiv y))) a).2 h
  rw [spaces.ofKan_vertexEquiv] at h₁
  refine (hasCohomologyParity_iff_of_iso (pullbackSymmetry _ _ ≪≫ eqToIso (congrArg
    (fun t : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} ↦ pullback pointedSpacesProjection t)
    (yonedaEquiv_symm_zero y).symm)) a).2 h₁

private theorem hasCohomologyParity_of_vertex {K : SSet.{u + 1}} (f : K ⟶ spaces.{u})
    (t : (Δ[0] : SSet.{u + 1}) ⟶ K) {a : ZMod 2} (h : HasSpaceParity (yonedaEquiv (t ≫ f)) a) :
    HasCohomologyParity (pullback (pullback.snd pointedSpacesProjection.{u} f) t) a := by
  have h' := h.fiber
  rw [Equiv.symm_apply_apply] at h'
  exact (hasCohomologyParity_iff_of_iso (pullbackLeftPullbackSndIso _ f t) a).1 h'

/-- The shape of pushout diagrams is small. -/
theorem small_pushoutShape : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{u + 1}) := by
  rintro ⟨d⟩
  have h : Function.Injective (((Λ[2, 0] : (Δ[2] : SSet.{u + 1}).Subcomplex).ι).app (op d)) :=
    (mono_iff_injective _).1 inferInstance
  have : Finite ((Λ[2, 0] : SSet.{u + 1}).obj (op d)) := Finite.of_injective _ h
  infer_instance

/-- The parity of a pushout of spaces is the sum of the parities of the three given spaces. -/
theorem hasSpaceParity_colimitConeApex {d : (Λ[2, 0] : SSet.{u + 1}) ⟶ spaces.{u}}
    {q : simplicialRightCone (Λ[2, 0] : SSet.{u + 1}) ⟶ spaces.{u}}
    (hqd : simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫ q = d)
    (hq : IsColimitDiagram q) {a b c : ZMod 2}
    (ha : HasSpaceParity (yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₁ ≫ d)) a)
    (hb : HasSpaceParity (yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₂ ≫ d)) b)
    (hc : HasSpaceParity (yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ horn₂₀.ι₀₁ ≫ d)) c) :
    HasSpaceParity (colimitConeApex (K := (Λ[2, 0] : SSet.{u + 1})) q) (a + b + c) := by
  subst hqd
  have := small_pushoutShape.{u}
  exact (hasCohomologyParity_iff_of_toKanIso (pointedColimitApexTotalIso q hq) _).1
    (hasCohomologyParity_of_horn (p := pullback.snd _ _)
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        leftFibrations_pointedSpacesProjection)
      (hasCohomologyParity_of_vertex _ _ ha) (hasCohomologyParity_of_vertex _ _ hb)
      (hasCohomologyParity_of_vertex _ _ hc))

end

end HigherToposTheory.ModTwoParity
