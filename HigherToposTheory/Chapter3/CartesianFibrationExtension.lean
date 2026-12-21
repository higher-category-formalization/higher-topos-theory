module

public import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherToposTheory.Chapter2.CartesianFiberwiseEquivalence
import HigherToposTheory.Chapter3.CartesianCategoricalEquivalenceBaseChange
import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import HigherToposTheory.Chapter3.MarkedCartesianBaseChange
import HigherToposTheory.Chapter3.MarkedPushoutProducts
import HigherToposTheory.Chapter3.SharpRightAnodyne
import LeanFormalizations.Quasicategories.CategoricalProducts
import LeanFormalizations.Quasicategories.CofinalRestriction
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence

/-!
# Extension of Cartesian fibrations across categorical equivalences

[HTT Corollary 3.3.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=223)
(April 2017, printed p. 205). Replacement of the bases gives an inverse up to
coherent homotopy. Lift that homotopy with the natural Cartesian marking and
restrict the resulting comparison to the actual pullback over the original base.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem categoricalEquivalences_coherentEndpoint (X : SSet.{u})
    (v : coherentIso.{u} _⦋0⦌) :
    categoricalEquivalences (lift (𝟙 X) (SSet.const v) : X ⟶ X ⊗ coherentIso) := by
  let i : (Δ[0] : SSet.{u}) ⟶ coherentIso := SSet.const v
  have hi : categoricalEquivalences i := by
    apply categoricalEquivalences.of_postcomp i (terminal.from coherentIso)
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
    let : IsIso (i ≫ terminal.from coherentIso) :=
      isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
    exact categoricalEquivalences.of_isIso _
  let s : X ⟶ X ⊗ (Δ[0] : SSet.{u}) :=
    lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X)
  have : IsIso s := by
    refine ⟨fst X (Δ[0] : SSet.{u}), ?_, ?_⟩
    · simp [s]
    · apply CartesianMonoidalCategory.hom_ext
      · simp [s]
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hs : s ≫ (X ◁ i) = (lift (𝟙 X) (SSet.const v) : X ⟶ X ⊗ coherentIso) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [s, i, SSet.comp_const]
  rw [← hs]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso s) (hi.whiskerLeft X)

namespace MarkedSSet

private def coherentEndpoint (X : MarkedSSet.{u}) (v : coherentIso.{u} _⦋0⦌) :
    X ⟶ X ⊗ sharp.obj coherentIso :=
  lift (𝟙 X) ((sharpHomEquiv X _).symm (SSet.const v))

private theorem markedAnodyne_coherentEndpoint (X : MarkedSSet.{u})
    (v : coherentIso.{u} _⦋0⦌) : markedAnodyne (coherentEndpoint X v) := by
  let i : (Δ[0] : SSet.{u}) ⟶ coherentIso := SSet.const v
  let p := SSet.stdSimplex.isTerminalObj₀.from coherentIso.{u}
  have hp : (monomorphisms SSet.{u}).rlp p := by
    intro A B j hj
    constructor
    intro a b sq
    let st : CommSq a j (terminal.from coherentIso) (terminal.from B) :=
      ⟨terminal.hom_ext _ _⟩
    obtain ⟨l⟩ := ((coherentIso.rlp_terminal_from j hj).sq_hasLift st).exists_lift
    exact ⟨⟨l.l, l.fac_left, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  have hi := rightAnodyneExtensions_of_section hp i (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  let P := sharp.obj (Δ[0] : SSet.{u})
  let s : X ⟶ X ⊗ P := lift (𝟙 X) ((sharpHomEquiv X _).symm
    (SSet.stdSimplex.isTerminalObj₀.from X.obj))
  have : IsIso s := by
    refine ⟨fst X P, ?_, ?_⟩
    · simp [s]
    · apply CartesianMonoidalCategory.hom_ext
      · simp [s]
      · apply MarkedSSet.hom_ext
        exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hs : s ≫ (X ◁ sharp.map i) = coherentEndpoint X v := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [s, coherentEndpoint]
    · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, lift_snd, coherentEndpoint, lift_snd]
      apply MarkedSSet.hom_ext
      exact SSet.comp_const _ _
  rw [← hs, markedAnodyne_iff_llp_rlp]
  exact markedAnodyne.rlp.llp.comp_mem _ _ (markedAnodyne.rlp.llp.of_isIso s)
    ((markedAnodyne_iff_llp_rlp _).1
      (markedAnodyne_whiskerLeft (markedAnodyne_sharp_map_of_rightAnodyne hi) X))

/-- A coherent homotopy of base maps lifts from a naturally marked map to a Cartesian fibration.
If the initial map of total spaces is a categorical equivalence, so is the final endpoint. -/
private theorem exists_equivalence_over_coherentHomotopy
    {M : MarkedSSet.{u}} {Z B : SSet.{u}} {a : Z ⟶ B} (ha : IsCartesianFibration a)
    (f : M ⟶ natural a ha) (hf : categoricalEquivalences f.hom)
    (H : M.obj ⊗ coherentIso.{u} ⟶ B)
    (h₀ : lift (𝟙 M.obj) (SSet.const coherentIso.x₀) ≫ H = f.hom ≫ a) :
    ∃ g : M ⟶ natural a ha, categoricalEquivalences g.hom ∧
      g.hom ≫ a = lift (𝟙 M.obj) (SSet.const coherentIso.x₁) ≫ H := by
  let b := (sharpHomEquiv (M ⊗ sharp.obj coherentIso) B).symm H
  have sq : CommSq f (coherentEndpoint M coherentIso.x₀) (naturalHom a ha) b :=
    ⟨MarkedSSet.hom_ext h₀.symm⟩
  obtain ⟨l⟩ := ((rlp_markedAnodyne_naturalHom ha _
    (markedAnodyne_coherentEndpoint M coherentIso.x₀)).sq_hasLift sq).exists_lift
  let g := coherentEndpoint M coherentIso.x₁ ≫ l.l
  have hLeft : (lift (𝟙 M.obj) (SSet.const coherentIso.x₀) : M.obj ⟶ M.obj ⊗ coherentIso) ≫
      l.l.hom = f.hom := congrArg Hom.hom l.fac_left
  have hl := categoricalEquivalences.of_precomp _ l.l.hom
    (categoricalEquivalences_coherentEndpoint M.obj coherentIso.x₀) (hLeft.symm ▸ hf)
  refine ⟨g, categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_coherentEndpoint M.obj coherentIso.x₁) hl, ?_⟩
  exact congrArg (fun k : M ⊗ sharp.obj coherentIso ⟶ sharp.obj B ↦
    (coherentEndpoint M coherentIso.x₁ ≫ k).hom) l.fac_right

end MarkedSSet

open MarkedSSet

/-- **HTT Corollary 3.3.1.2.** A Cartesian fibration over `S` extends across a categorical
equivalence `i : S ⟶ T`, up to Cartesian equivalence with the actual pullback along `i`. -/
theorem IsCartesianFibration.exists_extension_of_categoricalEquivalence
    {X S T : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    {i : S ⟶ T} (hi : SimplicialMap.IsCategoricalEquivalence i) :
    ∃ (Y : SSet.{u}) (q : Y ⟶ T) (_ : IsCartesianFibration q)
      (hqS : IsCartesianFibration (pullback.snd q i))
      (f : MarkedSSetOver.mk (natural p hp) p ⟶
        MarkedSSetOver.mk (natural (pullback.snd q i) hqS) (pullback.snd q i)),
      MarkedSSet.IsCartesianEquivalence f := by
  let j := quasicategoryReplacementUnit.app S
  let k := quasicategoryReplacementUnit.app T
  let e := quasicategoryReplacement.map i
  have he : categoricalEquivalences e :=
    (categoricalEquivalences_quasicategoryReplacement_map_iff i).2 hi.categoricalEquivalences
  obtain ⟨r, hLeft, hRight⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hr : categoricalEquivalences r :=
    (categoricalEquivalences_iff_exists_inverse r).2 ⟨e, hRight, hLeft⟩
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq hLeft.symm
  have hj := innerAnodyneExtensions_quasicategoryReplacementUnit S
  have hk := innerAnodyneExtensions_quasicategoryReplacementUnit T
  obtain ⟨Z, a, ha, haS, m, hmFib⟩ := hp.exists_extension_of_innerAnodyne hj
  let m' : X ⟶ pullback a j := m.left.hom
  let w : m' ≫ pullback.snd a j = p := congrArg Hom.hom (Over.w m)
  let b : natural p hp ⟶ natural a ha :=
    m.left ≫ naturalBaseChangeMap (IsPullback.of_hasPullback a j) ha
  have wb : b.hom ≫ a = p ≫ j := by
    change (m' ≫ pullback.fst a j) ≫ a = p ≫ j
    rw [Category.assoc, pullback.condition, ← Category.assoc, w]
  have total {p' : X ⟶ S} (w' : m' ≫ pullback.snd a j = p') (hp' : IsCartesianFibration p')
      (hEdge : ∀ d : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p' d →
        IsCartesianEdge (pullback.snd a j) (d ≫ m'))
      (hFib : ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
        SimplicialMap.IsCategoricalEquivalence (baseChangeMap w' v)) :
      SimplicialMap.IsCategoricalEquivalence m' := by
    subst p'
    exact categoricalEquivalence_of_cartesianFibration_vertexFibers m' (pullback.snd a j)
      hp' haS hEdge (fun v ↦ hFib (SSet.const v))
  have hm := total w hp (fun _ hedge ↦ m.left.map_mem hedge) hmFib
  have hb : categoricalEquivalences b.hom :=
    (hm.comp (ha.isCategoricalEquivalence_pullback_fst
      (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions hj))).categoricalEquivalences
  let H' := ((p ≫ j) ▷ coherentIso.{u}) ≫ H
  have endpoint (v : coherentIso.{u} _⦋0⦌) :
      lift (𝟙 X) (SSet.const v) ≫ H' =
        (p ≫ j) ≫ lift (𝟙 _) (SSet.const v) ≫ H := by
    rw [← Category.assoc, lift_whiskerRight, Category.id_comp, ← Category.assoc (p ≫ j),
      comp_lift, Category.comp_id, SSet.comp_const]
  obtain ⟨g, hg, wg⟩ := exists_equivalence_over_coherentHomotopy ha b hb H'
    (by
      change lift (𝟙 X) (SSet.const coherentIso.x₀) ≫ H' = b.hom ≫ a
      rw [endpoint, h₀, Category.comp_id, wb])
  let t := k ≫ r
  let q := pullback.snd a t
  have hq : IsCartesianFibration q := isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback a t) ha
  have hqS := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q i) hq
  change g.hom ≫ a = lift (𝟙 X) (SSet.const coherentIso.x₁) ≫ H' at wg
  have ws : g.hom ≫ a = (p ≫ i) ≫ t := by
    have hn : j ≫ e = i ≫ k := (quasicategoryReplacementUnit.naturality i).symm
    calc
      _ = (p ≫ j) ≫ e ≫ r := by rw [wg, endpoint, h₁]
      _ = (p ≫ (j ≫ e)) ≫ r := by simp only [Category.assoc]
      _ = (p ≫ i) ≫ t := by rw [hn]; simp only [t, Category.assoc]
  let c : X ⟶ pullback a t := pullback.lift g.hom (p ≫ i) ws
  have hcf : c ≫ pullback.fst a t = g.hom := pullback.lift_fst _ _ _
  have hcs : c ≫ q = p ≫ i := pullback.lift_snd _ _ _
  let f : X ⟶ pullback q i := pullback.lift c p hcs
  have hff : f ≫ pullback.fst q i = c := pullback.lift_fst _ _ _
  have wf : f ≫ pullback.snd q i = p := pullback.lift_snd _ _ _
  have hfEdge (d : (Δ[1] : SSet.{u}) ⟶ X) (hd : IsCartesianEdge p d) :
      IsCartesianEdge (pullback.snd q i) (d ≫ f) := by
    apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback q i)
    rw [Category.assoc, hff]
    apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback a t)
    rw [Category.assoc, hcf]
    exact g.map_mem hd
  have ht : SimplicialMap.IsCategoricalEquivalence t :=
    (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions hk).comp
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences r hr)
  have hproj := (hq.isCategoricalEquivalence_pullback_fst hi).comp
    (ha.isCategoricalEquivalence_pullback_fst ht)
  have hf : SimplicialMap.IsCategoricalEquivalence f := by
    apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    apply categoricalEquivalences.of_postcomp _ _ hproj.categoricalEquivalences
    rw [← Category.assoc, hff, hcf]
    exact hg
  exact ⟨_, q, hq, hqS, (naturalOverHomEquiv hp hqS).symm ⟨Over.homMk f wf, hfEdge⟩,
    ((cartesianFibrationEquivalence_tfae hp hqS f wf hfEdge).out 1 3).mp hf⟩

end HigherToposTheory
