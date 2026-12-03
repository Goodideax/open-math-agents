import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1
import Mathlib.Data.Fin.Tuple.Sort

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H2.R1.H4.R1
-- Credit: @Goodideax
/-!
Classifies all non-isomorphic (3, 5; 10) graphs on L = {0..9} with 3 <= deg_L <= 4
in the H4 internal degree-sum regime (38..40) and normalizes G[L] via
Equiv.Perm (Fin 24) fixing R = {10..23} onto 4 canonical adjacency matrices
partitioned across 4 sub-hypotheses.
-/

open RamseyNumbers SimpleGraph Finset
open scoped Classical

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1_H4_R1

private def allI (n : Nat) (p : Fin n → Bool) : Bool :=
  (List.finRange n).all p

private theorem takeI {n : Nat} {p : Fin n → Bool} (h : allI n p = true) (i : Fin n) :
    p i = true := List.all_eq_true.mp h i (List.mem_finRange i)

private def bitIdx5 (a b : Nat) : Nat :=
  if a == 0 && b == 1 then 0
  else if a == 0 && b == 2 then 1
  else if a == 0 && b == 3 then 2
  else if a == 0 && b == 4 then 3
  else if a == 1 && b == 2 then 4
  else if a == 1 && b == 3 then 5
  else if a == 1 && b == 4 then 6
  else if a == 2 && b == 3 then 7
  else if a == 2 && b == 4 then 8
  else 9

private def adjR5 (r a b : Nat) : Bool :=
  if a < b then r.testBit (bitIdx5 a b)
  else if b < a then r.testBit (bitIdx5 b a)
  else false

private def pop5 (m : Nat) : Nat :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
  (if m.testBit 4 then 1 else 0)

private def noTriR5 (r : Nat) : Bool :=
  allI 5 fun a => allI 5 fun b => allI 5 fun c =>
    !(adjR5 r a.val b.val && adjR5 r a.val c.val && adjR5 r b.val c.val)

private def noIndep4R5 (r : Nat) : Bool :=
  (adjR5 r 1 2 || adjR5 r 1 3 || adjR5 r 1 4 || adjR5 r 2 3 || adjR5 r 2 4 || adjR5 r 3 4) &&
  (adjR5 r 0 2 || adjR5 r 0 3 || adjR5 r 0 4 || adjR5 r 2 3 || adjR5 r 2 4 || adjR5 r 3 4) &&
  (adjR5 r 0 1 || adjR5 r 0 3 || adjR5 r 0 4 || adjR5 r 1 3 || adjR5 r 1 4 || adjR5 r 3 4) &&
  (adjR5 r 0 1 || adjR5 r 0 2 || adjR5 r 0 4 || adjR5 r 1 2 || adjR5 r 1 4 || adjR5 r 2 4) &&
  (adjR5 r 0 1 || adjR5 r 0 2 || adjR5 r 0 3 || adjR5 r 1 2 || adjR5 r 1 3 || adjR5 r 2 3)

private def validCross5 (r m : Nat) : Bool :=
  (decide (pop5 m = 2) || decide (pop5 m = 3)) &&
  allI 5 fun u => allI 5 fun v =>
    !(m.testBit u.val && m.testBit v.val && adjR5 r u.val v.val)

private def sel4 (m0 m1 m2 m3 k : Nat) : Nat :=
  if k = 0 then m0 else if k = 1 then m1 else if k = 2 then m2 else m3

private def buildAdj4 (r m0 m1 m2 m3 : Nat) (i j : Fin 10) : Bool :=
  if i.val = 0 then decide (1 ≤ j.val ∧ j.val ≤ 4)
  else if j.val = 0 then decide (1 ≤ i.val ∧ i.val ≤ 4)
  else if i.val ≤ 4 then
    if j.val ≤ 4 then false
    else (sel4 m0 m1 m2 m3 (i.val - 1)).testBit (j.val - 5)
  else if j.val ≤ 4 then
    (sel4 m0 m1 m2 m3 (j.val - 1)).testBit (i.val - 5)
  else adjR5 r (i.val - 5) (j.val - 5)

private def rowDeg10 (g : Fin 10 → Fin 10 → Bool) (i : Fin 10) : Nat :=
  (if g i 0 then 1 else 0) + (if g i 1 then 1 else 0) + (if g i 2 then 1 else 0) +
  (if g i 3 then 1 else 0) + (if g i 4 then 1 else 0) + (if g i 5 then 1 else 0) +
  (if g i 6 then 1 else 0) + (if g i 7 then 1 else 0) + (if g i 8 then 1 else 0) +
  (if g i 9 then 1 else 0)

private def degAndSumOk (sLo sHi : Nat) (g : Fin 10 → Fin 10 → Bool) : Bool :=
  let d5 := rowDeg10 g 5
  if !(decide (3 ≤ d5 ∧ d5 ≤ 4)) then false else
  let d6 := rowDeg10 g 6
  if !(decide (3 ≤ d6 ∧ d6 ≤ 4)) then false else
  let d7 := rowDeg10 g 7
  if !(decide (3 ≤ d7 ∧ d7 ≤ 4)) then false else
  let d8 := rowDeg10 g 8
  if !(decide (3 ≤ d8 ∧ d8 ≤ 4)) then false else
  let d9 := rowDeg10 g 9
  if !(decide (3 ≤ d9 ∧ d9 ≤ 4)) then false else
  let d0 := rowDeg10 g 0
  let d1 := rowDeg10 g 1
  let d2 := rowDeg10 g 2
  let d3 := rowDeg10 g 3
  let d4 := rowDeg10 g 4
  decide (3 ≤ d0 ∧ d0 ≤ 4) && decide (3 ≤ d1 ∧ d1 ≤ 4) &&
  decide (3 ≤ d2 ∧ d2 ≤ 4) && decide (3 ≤ d3 ∧ d3 ≤ 4) &&
  decide (3 ≤ d4 ∧ d4 ≤ 4) &&
  let s := d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8 + d9
  decide (sLo ≤ s ∧ s ≤ sHi)

private def noIndepFive10 (g : Fin 10 → Fin 10 → Bool) : Bool :=
  allI 10 fun a => allI 10 fun b =>
    !decide (a < b) || g a b ||
    allI 10 fun c =>
      !decide (b < c) || g a c || g b c ||
      allI 10 fun d =>
        !decide (c < d) || g a d || g b d || g c d ||
        allI 10 fun e =>
          !decide (d < e) || g a e || g b e || g c e || g d e

private def digit10 (w i : Nat) : Fin 10 :=
  Fin.ofNat 10 ((w >>> (4 * i)) % 16)

private def distinct10 (d : Fin 10 → Fin 10) : Bool :=
  allI 10 fun i => allI 10 fun j => decide (i = j) || decide (d i ≠ d j)

private theorem inj10 {d : Fin 10 → Fin 10} (ok : distinct10 d = true) :
    Function.Injective d := by
  intro i j eq
  have t := takeI (takeI ok i) j
  simpa [eq] using t

private def isoCheck (g : Fin 10 → Fin 10 → Bool) (targets : List Nat) (w : Nat) : Bool :=
  match targets[w >>> 40]? with
  | none => false
  | some tgt =>
    let d (i : Fin 10) := digit10 w i.val
    distinct10 d && allI 10 fun i => allI 10 fun j =>
      decide (g i j = tgt.testBit (10 * (d i).val + (d j).val))

private def lookupStream : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, stream, key =>
    if stream = 0 then 0
    else if stream % 1073741824 = key then (stream >>> 30) % 70368744177664
    else lookupStream fuel (stream >>> 77) key

private def packKey4 (r m0 m1 m2 m3 : Nat) : Nat :=
  r ||| (m0 <<< 10) ||| (m1 <<< 15) ||| (m2 <<< 20) ||| (m3 <<< 25)

private def checkOneR (sLo sHi : Nat) (targets : List Nat) (fuel stream r : Nat) : Bool :=
  !noTriR5 r || !noIndep4R5 r ||
  let vm := (List.range 32).filter (validCross5 r)
  vm.all fun m0 =>
    (vm.filter fun x => decide (m0 ≤ x)).all fun m1 =>
      (vm.filter fun x => decide (m1 ≤ x)).all fun m2 =>
        (vm.filter fun x => decide (m2 ≤ x)).all fun m3 =>
          let g := buildAdj4 r m0 m1 m2 m3
          !(degAndSumOk sLo sHi g && noIndepFive10 g) ||
          isoCheck g targets (lookupStream fuel stream (packKey4 r m0 m1 m2 m3))

private def checkChunk (sLo sHi : Nat) (targets : List Nat) (fuel stream lo : Nat) : Nat → Bool
  | 0 => true
  | cnt + 1 => checkOneR sLo sHi targets fuel stream lo && checkChunk sLo sHi targets fuel stream (lo + 1) cnt

private def RangeCovered (sLo sHi : Nat) (targets : List Nat) (lo hi : Nat) : Prop :=
  ∀ r, lo ≤ r → r < hi → noTriR5 r = true → noIndep4R5 r = true →
  ∀ m0 m1 m2 m3, m0 < 32 → m1 < 32 → m2 < 32 → m3 < 32 →
  m0 ≤ m1 → m1 ≤ m2 → m2 ≤ m3 →
  validCross5 r m0 = true → validCross5 r m1 = true → validCross5 r m2 = true → validCross5 r m3 = true →
  degAndSumOk sLo sHi (buildAdj4 r m0 m1 m2 m3) = true →
  noIndepFive10 (buildAdj4 r m0 m1 m2 m3) = true →
  ∃ w, isoCheck (buildAdj4 r m0 m1 m2 m3) targets w = true

private theorem chunk_sound (sLo sHi : Nat) (targets : List Nat) (fuel stream lo cnt : Nat)
    (hok : checkChunk sLo sHi targets fuel stream lo cnt = true) :
    RangeCovered sLo sHi targets lo (lo + cnt) := by
  induction cnt generalizing lo with
  | zero => intro r hlo hhi; omega
  | succ cnt ih =>
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hok
    intro r hlo hhi htri hind4 m0 m1 m2 m3 l0 l1 l2 l3 le01 le12 le23 vc0 vc1 vc2 vc3 hd hi5
    by_cases heq : r = lo
    · subst heq
      unfold checkOneR at hhead
      simp only [htri, hind4, Bool.not_true, Bool.false_or] at hhead
      let vm := (List.range 32).filter (validCross5 r)
      have hm0 : m0 ∈ vm := by simp [vm, l0, vc0]
      have hm1 : m1 ∈ vm.filter (fun x => decide (m0 ≤ x)) := by simp [vm, l1, le01, vc1]
      have hm2 : m2 ∈ vm.filter (fun x => decide (m1 ≤ x)) := by simp [vm, l2, le12, vc2]
      have hm3 : m3 ∈ vm.filter (fun x => decide (m2 ≤ x)) := by simp [vm, l3, le23, vc3]
      have s0 := List.all_eq_true.mp hhead m0 hm0
      have s1 := List.all_eq_true.mp s0 m1 hm1
      have s2 := List.all_eq_true.mp s1 m2 hm2
      have s3 := List.all_eq_true.mp s2 m3 hm3
      change (!(degAndSumOk sLo sHi (buildAdj4 r m0 m1 m2 m3) && noIndepFive10 (buildAdj4 r m0 m1 m2 m3)) || isoCheck (buildAdj4 r m0 m1 m2 m3) targets _) = true at s3
      simp only [hd, hi5, Bool.and_self, Bool.not_true, Bool.false_or] at s3
      exact ⟨_, s3⟩
    · exact ih (lo + 1) htail r (by omega) (by omega) htri hind4 m0 m1 m2 m3 l0 l1 l2 l3 le01 le12 le23 vc0 vc1 vc2 vc3 hd hi5

private theorem merge_range {sLo sHi : Nat} {targets : List Nat} {a b c : Nat}
    (h1 : RangeCovered sLo sHi targets a b) (h2 : RangeCovered sLo sHi targets b c) :
    RangeCovered sLo sHi targets a c := by
  intro r hlo hhi
  by_cases hlt : r < b
  · exact h1 r hlo hlt
  · exact h2 r (by omega) hhi

private def allTargets : List Nat := [0x7838118b851b41d06a1a841e, 0x7838158a851b81d06a1a841e, 0x783c168a450b81e0741a841e, 0x78781e18661b81e06619841e]

private theorem chk_0 : RangeCovered 38 40 allTargets 0 16 :=
  chunk_sound 38 40 allTargets 1 0 0 16 (by decide +kernel)
private theorem chk_1 : RangeCovered 38 40 allTargets 16 32 :=
  chunk_sound 38 40 allTargets 21 0x84864d120ea3ce6860f412163579084e6b4307a0909b2c83c2739a283b090d8a1e41479ad141d82f2b0c42861ce6960d428967524310e6b4b06a044b3aa1908738b583506259d4d08439a5ac1a8512eca86421ce69a0cc17985642130e6b4d0660c4bb2a1908734d68330225d950c8435a6b419832eb0c42861ce6a60b429867524310e6b5305a04c33aa19087393982d06619d4d08439a9cc168530eca86421ce6aa0ac19785642130e6b550560cc3b2a19087355a82b0261d950c8435aad415 16 16 (by decide +kernel)
private theorem chk_2 : RangeCovered 38 40 allTargets 32 48 :=
  chunk_sound 38 40 allTargets 21 0x84846d120ea3ce58617412613579084e5ac30ba0bacc310a18739638590a1a5d490c4396b1c2c810d2ea86421ce1ce16418697534210e58e70b20918b2c83c2739648570918ca1e414796b242b850f2ca86421ce59a14c17895642130e5acd0a60c3cb2a190872cd6853021e5950c842d66b429832af0c42861ce5a613429687524310e5ad309a04b43aa19087393984d065a1d4d0843969cc268530eac86421ce66c11c19786542130e673608e0cc3ab219087336b0470261d590c84339b5823 32 16 (by decide +kernel)
private theorem chk_3 : RangeCovered 38 40 allTargets 48 64 :=
  chunk_sound 38 40 allTargets 19 0x21cc3b2a19087393986d050855e4218f9c90c3e82642ad210e9ce49a1cc26438275901e49ad0e6013421abc80f313986d00a190d5e407949cc3680486d120ae3ce4e41b402438690571e72710da03a1c8310c2f273606d01e410c85a179c98c36832aed042861ce5661a429685724310e56b30d204b42ba190873939869065a15cd0843959cc34832ead042861ce66619429865724310e67330ca04c32ba190873939865066195cd0843999cc32 48 16 (by decide +kernel)
private theorem chk_4 : RangeCovered 38 40 allTargets 64 80 :=
  chunk_sound 38 40 allTargets 21 0x84486d120ea3ce38627416213579084e39c313a0abcc310a18738e389909a25d490c438e71c4c80d12ea86421ce1ce26416897534210e38e71320acbc310a18738e589509a61d490c438e72c4a80d30ea86421ce2d625416987534210e396b12a0990b2c843a7391708f0990ca1d64079173847850f2ac86421ce55c22c17896542130e56ae1160c3cab2190872ae708b021e5590c842b5738458512eac86421ce65c21c17986542130e672e10e0c4bab21908732e70870225d590c8433973843 64 16 (by decide +kernel)
private theorem chk_5 : RangeCovered 38 40 allTargets 80 96 :=
  chunk_sound 38 40 allTargets 19 0x21c4bb2a1908738b58b5049055e4218f9c50c5e80c5086af203cc2d62d404739068215e516b16a041321abc80f18b58b50108da2415c79c5a85a808470d20ae3ce2d22d409704321685e716316a0acbb410a18738d58b109a615c90c438d6ac5880d30ae86421ce2d62c416985734210e356b1620918ab483c2739550ab0918e09e414795aa85582f2ad042861ce65629428965724310e672b14a044b2ba1908738b58a5062595cd0843995ac52 80 16 (by decide +kernel)
private theorem chk_6 : RangeCovered 38 40 allTargets 96 112 :=
  chunk_sound 38 40 allTargets 19 0x21c3cb2a1908738738d9048515e4218f9c30c6e8086f20d042bcc1ce36406824357901e50e71b2043121abc80f18738d9010c9a2415c79c3986c808650d20ae3ce1ca36409074321685e70e31b20abcb410a18738d38d109a255c90c438d69c6880d12ae86421ce1ce34416895734210e34e71a20bacb410a18739538c90a1a55c90c4395a9c64810d2ae86421ce1ce32418695734210e54e71920909ab483c2739930c7090da09e414799c9863 96 16 (by decide +kernel)
private theorem chk_7 : RangeCovered 38 40 allTargets 112 128 :=
  chunk_sound 38 40 allTargets 10 0x104851d64218f9c28c7c82482eb210c7ce2463d422438690751e71a31e20b10a9bc84271ad18f105085d64218f9c88c76848470d20ea3ce5463a412615379084e56a31d2121943483a8f39918e5048594de421399c8c72 112 16 (by decide +kernel)
private theorem chk_8 : RangeCovered 38 40 allTargets 128 144 :=
  chunk_sound 38 40 allTargets 21 0x8484c7120ea3ad58a46c12631579084d5ac52360bac4b10a186b5639190a19e5490c4356b1c8c810cf2a86421ad1ce46418679534210d58e7232091b0ac83c26b56491709188e1e414756b248b850ed2a86421ad59645417859642130d5acb22a0c3b4aa19086acb5915021da550c842d65ac8a832b0ec42861ad5aa42c29678524310d5ad521604b3c2a19086b55a90b0659e14d084356ad4858530aec86421ad66c41c19768542130d673620e0cc2bb219086b36b10702615d90c84339b5883 128 16 (by decide +kernel)
private theorem chk_9 : RangeCovered 38 40 allTargets 144 160 :=
  chunk_sound 38 40 allTargets 19 0x21cc33aa19086b55a92b050945e4218f5aa149d8264a2d210e9ad5164d426483275901d516b26a013241abc80eb15a92b00918e2415c75aad09580508c6b20e3aad644ac02483690571d6ab125603a498310c2eab5512b01e500c85a175aa9495812cb0e86421ad56a4a419567821340d6ab32520cb2c3990a06ab599290a5961c850c3559cc94832ecb042861ad66a48c29856724310d673524604c2b3a19086b55a923066159cd084359ad491 144 16 (by decide +kernel)
private theorem chk_10 : RangeCovered 38 40 allTargets 160 176 :=
  chunk_sound 38 40 allTargets 19 0x21cc32ba19086736b14704d485a241d316b1cac84d0864af2038b1ce56414521789063c5ac92ae01321c2bc80e716b1470091a0e415c739b50a380490c720ae39cda451c02843659071cdad128e03a481b10c2e6d6494701e50c085a1739b18a3812caf0864219cdac51419568721340ce6d328a0cb2bc190a066d699450a595e0850c3369cca2812ceb0864219cdac50c19586721340ce6d52860cb3ac190a066d6a9430a59d60850c336ad4a1 160 16 (by decide +kernel)
private theorem chk_11 : RangeCovered 38 40 allTargets 176 192 :=
  chunk_sound 38 40 allTargets 1 0 176 16 (by decide +kernel)
private theorem chk_12 : RangeCovered 38 40 allTargets 192 208 :=
  chunk_sound 38 40 allTargets 1 0 192 16 (by decide +kernel)
private theorem chk_13 : RangeCovered 38 40 allTargets 208 224 :=
  chunk_sound 38 40 allTargets 11 0x20aa390c3481e28b59b505149c62418f15aa8d58264ac3210e99cd1669426482375901cd16b34a091b28c83c2673551a30918a0de414735aa8d1850ecb2864219cd5668417856942130cd6ab3420c3b2ca190866ab59a1021d9650c842b55acd0 208 16 (by decide +kernel)
private theorem chk_14 : RangeCovered 38 40 allTargets 224 240 :=
  chunk_sound 38 40 allTargets 11 0x20aba10b4481e28739d904d4986241d315a9ce484d0846af2038a9ce72414257190863ce68638e121341c83a8e73531c30498d45e421335a98e182eb0d2428619cd4e70428675924310cd6a73820433aca1908672739c10619d64d08433539ce0 224 16 (by decide +kernel)
private theorem chk_15 : RangeCovered 38 40 allTargets 240 256 :=
  chunk_sound 38 40 allTargets 1 0 240 16 (by decide +kernel)
private theorem chk_16 : RangeCovered 38 40 allTargets 256 272 :=
  chunk_sound 38 40 allTargets 21 0x8448c7120ea3ad38a86c16231579084d39c54360abc4b10a186b4e3a1909a1e5490c434e71d0c80d0f2a86421ad1ce86416879534210d38e74320acc3b10a186b4e6a1309a5e1490c434e7350980d2f0a86421ad35a84c16978534210d39ad42609930ac843a6b51720f09908e1d64075173907850eb2c86421ad4dc83417869542130d4e6e41a0c3acb219086a6e720d021d6590c84273739068512aec86421ad65c81c17968542130d672e40e0c4abb219086b2e720702255d90c8433973903 256 16 (by decide +kernel)
private theorem chk_17 : RangeCovered 38 40 allTargets 272 288 :=
  chunk_sound 38 40 allTargets 19 0x21c4b3aa19086b4d6a33049145e4218f5a6151d80c4906af203ac35a8cc04793068215d49ad46602131c482b8eb4d6233020918d641c74d6a919808506d20ae3ad3528cc09740321685d69a5466034ac3a19086b4d6a3105659e084d035a6ad1882d2b0e64281a6b568c426958721430d356b462091a8b483c26b53622d091a0c9e4147539b11682f2cb042861ad65a88c28956724310d672d446044ab3a19086b4d6a23062559cd0843596b511 272 16 (by decide +kernel)
private theorem chk_18 : RangeCovered 38 40 allTargets 288 304 :=
  chunk_sound 38 40 allTargets 1 0 288 16 (by decide +kernel)
private theorem chk_19 : RangeCovered 38 40 allTargets 304 320 :=
  chunk_sound 38 40 allTargets 11 0x20aa138c3481e24d6a730515c862418f139b1368246ac320f099ccd899424682379051cce6c4ca099328c843a67326a630990a0dd6407326b531850ead2864219ccda98417865942130cce6d4c20c3ab4a1908666d6a61021d5a50c842736b530 304 16 (by decide +kernel)
private theorem chk_20 : RangeCovered 38 40 allTargets 320 336 :=
  chunk_sound 38 40 allTargets 19 0x21c4b2ba1908672e7287054c85a241d30e71d4c850c864af203871cea6415421786903c45ce51e03121c2bc80e70e7287011e40da085731739438084d0720ae39cb98a1c04286390571ce5ca50e04121b2c838e5ce4a87025d0c085a17397194380d2af0864219cb9ca1415968721340ce5cb50a0b4abc190a065ce5a8509a55e0850c32e5ad4280d2eb0864219cb9ca0c15986721340ce5cd5060b4bac190a065ce6a8309a5d60850c32e6b541 320 16 (by decide +kernel)
private theorem chk_21 : RangeCovered 38 40 allTargets 336 352 :=
  chunk_sound 38 40 allTargets 1 0 336 16 (by decide +kernel)
private theorem chk_22 : RangeCovered 38 40 allTargets 352 368 :=
  chunk_sound 38 40 allTargets 11 0x20baa10b4481e1873ad9054c986241d30d69d68850c846af203869ceb4412457190863ce58658e112341c83a8e72d32c30588d45e42132d6996182af0d2428619cb4eb0426875924310cb5a75820343aca190867273ac105a1d64d08432d39d60 352 16 (by decide +kernel)
private theorem chk_23 : RangeCovered 38 40 allTargets 368 384 :=
  chunk_sound 38 40 allTargets 1 0 368 16 (by decide +kernel)
private theorem chk_24 : RangeCovered 38 40 allTargets 384 400 :=
  chunk_sound 38 40 allTargets 19 0x21c3b4aa19086b473b19048551e4218f5a3158d80872e0d042bac1cec6406842357901d48e7632043211abc80e9473b19010d8a2415c75a3998c81208e642d0bad1cac6404382690571d68e36320abb4c10a186b4b3b1109a165c90c434b59d8880d0b2e86421ad1cec4416859734210d2ce76220bab4c10a186b533b090a1965c90c435399d84810cb2e86421ad1cec2418659734210d4ce7612090a9b483c26b593307090e189e414759c9983 384 16 (by decide +kernel)
private theorem chk_25 : RangeCovered 38 40 allTargets 400 416 :=
  chunk_sound 38 40 allTargets 10 0x10485d1641a0f5a28d9c8248e2b210c7ad24accc22483690751d69656620b1289bc842696b2b310509c564218f5a89595848506d20ea3ad4caca412651379084d4e65652121c13483a8eb592b23048558de421359c9591 400 16 (by decide +kernel)
private theorem chk_26 : RangeCovered 38 40 allTargets 416 432 :=
  chunk_sound 38 40 allTargets 11 0x20ab920b4481e2473b5904d5886241d31399da484d0486af203899ced2414275190863ce64668e121431c83a8e733334504994c5e421333999a282ead12428619ccced0428657924310cce676820432bca190867273b4106195e4d08433339da0 416 16 (by decide +kernel)
private theorem chk_27 : RangeCovered 38 40 allTargets 432 448 :=
  chunk_sound 38 40 allTargets 1 0 432 16 (by decide +kernel)
private theorem chk_28 : RangeCovered 38 40 allTargets 448 464 :=
  chunk_sound 38 40 allTargets 11 0x20ba920b4481e1473b99054d886241d30b59dc8850c486af203859cee4412475190863ce54670e112431c83a8e72b338505894c5e42132b599c282aed12428619cacee0426857924310cad677020342bca190867273b8105a15e4d08432b39dc0 448 16 (by decide +kernel)
private theorem chk_29 : RangeCovered 38 40 allTargets 464 480 :=
  chunk_sound 38 40 allTargets 1 0 464 16 (by decide +kernel)
private theorem chk_30 : RangeCovered 38 40 allTargets 480 496 :=
  chunk_sound 38 40 allTargets 12 0x438765943210ce4e77820ba90a34481e1273bd1055c851a240f1139de48242ea920d079c986f1412157490683ce4c5786021c83b410ae7073bc101a10c95e4073139de0810c864af203949cef0409043721685ce4e6782021b41482b8e7272bc1010e18a415c73938de0 480 16 (by decide +kernel)
private theorem chk_31 : RangeCovered 38 40 allTargets 496 512 :=
  chunk_sound 38 40 allTargets 1 0 496 16 (by decide +kernel)
private theorem chk_32 : RangeCovered 38 40 allTargets 512 528 :=
  chunk_sound 38 40 allTargets 21 0x844c87120ea36b39305c16321579084b39c982e0ac3cb10a185ace5c15099e25490c42ce72e0a80cf12a864216b2d705416789534210b396b82a0ac4bb10a185ace6c13099e61490c42ce7360980cf30a864216b35b04c16798534210b39ad82609b10ac843a5ad1740f09890e1d6406d173a07850af2c864216b4dd03417689542130b4e6e81a0c2bcb219085a6e740d0215e590c8427373a06850b2ec864216b55d02c17698542130b56ae8160c2cbb219085aae740b02165d90c842b573a05 512 16 (by decide +kernel)
private theorem chk_33 : RangeCovered 38 40 allTargets 528 544 :=
  chunk_sound 38 40 allTargets 1 0 528 16 (by decide +kernel)
private theorem chk_34 : RangeCovered 38 40 allTargets 544 560 :=
  chunk_sound 38 40 allTargets 19 0x21c34baa19085acd6c53049505e4218ed66262b80c8506af2036a35b14c04973068215b49ad8a602311c482b8dacd64530251c0c85a16d66a62981084c6b20e366b4d14c04823690571b59a58a6032cc3a19085acd6c51055a5e084d02d669e2882cb30e6428166b4f14426598721430b34e78a209298b483c25ad3644d09218c9e4146d39b22682ed2b0428616b55b10c28596724310b56ad886042cb3a19085acd6c43061659cd0842d56b621 544 16 (by decide +kernel)
private theorem chk_35 : RangeCovered 38 40 allTargets 560 576 :=
  chunk_sound 38 40 allTargets 11 0x20a9238c3481d24d6c73051d4862418e939b236824a6c320f095acd91a424862379051ace6c8d209b128c843a56b26c63098920dd6406b26b631850aed2864215acdb18417685942130ace6d8c20c2bb4a1908566d6c610215da50c842736b630 560 16 (by decide +kernel)
private theorem chk_36 : RangeCovered 38 40 allTargets 576 592 :=
  chunk_sound 38 40 allTargets 19 0x21c34aba190856ae748b0548c5a241d28e72e4a8508c64af203472d725415241786903a45ce91e03211c2bc80d68e748b0125c0da0856b173a45808c50720ae35ab9922c09473021685ad5ca916024131c82b8d6ae348b02108d9641c6ae7164580cb2f0864215ab9d22415698721340ad5c79120b2cbc190a055ce3c8909965e0850c2ae39e4480cf2b0864215ab9d20c15896721340ad5cd9060b3cac190a055ce6c83099e560850c2ae6b641 576 16 (by decide +kernel)
private theorem chk_37 : RangeCovered 38 40 allTargets 592 608 :=
  chunk_sound 38 40 allTargets 11 0x20ba290b4481d18b5cb50548d86241d28d6ae588508c46af20346ad72c412547190863ad58a956113241c83a8d6ad54a3058c945e4212ad6aa5182b0ed2428615ab5728426785924310ab5ab942033c2ca190856ab5ca1059e164d0842ad5ae50 592 16 (by decide +kernel)
private theorem chk_38 : RangeCovered 38 40 allTargets 608 624 :=
  chunk_sound 38 40 allTargets 1 0 608 16 (by decide +kernel)
private theorem chk_39 : RangeCovered 38 40 allTargets 624 640 :=
  chunk_sound 38 40 allTargets 1 0 624 16 (by decide +kernel)
private theorem chk_40 : RangeCovered 38 40 allTargets 640 656 :=
  chunk_sound 38 40 allTargets 19 0x21c33caa19085acb5d15049451e4218ed65268b80926e0d042b6a2d745406482357901b496ba2a023194482b8dacb551502501cc85a16d65a68a8108c46b20e365acd45404832690571b5963a2a032c4ba19085acb5d110559e6084d02d659e8882cb12e6428165acf44426589721430b2ce7a2209289b483c25ad5550b0920d89e4146d5aaa8582ecb30428616b4d741428569724310b4e6ba0a042b4ba19085acb5d050615a5cd0842d35ae82 640 16 (by decide +kernel)
private theorem chk_41 : RangeCovered 38 40 allTargets 656 672 :=
  chunk_sound 38 40 allTargets 11 0x20a93a0b4481d24b5d35051c9464218eb592a9584904c720ea35acd54a412563179084ace6aa5209b290c483a52735d25098a10d5e406935ae9282ecb12428615acd748428567924310ace6ba42042b3ca190856ab5d2106159e4d0842b35ae90 656 16 (by decide +kernel)
private theorem chk_42 : RangeCovered 38 40 allTargets 672 688 :=
  chunk_sound 38 40 allTargets 10 0x1049c51641a0ed648eaa824e82b20d076b24b54c22843690571b5927aa20b2909bc48259273d51051c8564218ed68a6a3849046d20ea36b4d351412561379084b4e69a8a124193483a8dad54d43049458de4212d5aa6a1 672 16 (by decide +kernel)
private theorem chk_43 : RangeCovered 38 40 allTargets 688 704 :=
  chunk_sound 38 40 allTargets 1 0 688 16 (by decide +kernel)
private theorem chk_44 : RangeCovered 38 40 allTargets 704 720 :=
  chunk_sound 38 40 allTargets 11 0x20b92a0b4841d16b35950a0990d641c68b59ec882ac6430f209459cf64412745190683ad546b16114231c82b8d6aa3d8905948c5e2412aa39ec480cb0f2864215aad760415678921340ad567b020b2c3c990a0556b3d8109961e4850c2ab39ec0 704 16 (by decide +kernel)
private theorem chk_45 : RangeCovered 38 40 allTargets 720 736 :=
  chunk_sound 38 40 allTargets 12 0x438675943210ad56bb420b928a34841d16b2db1049c55241a0eb550ed482a4e28d120748ad769412517490683ad549b46024983b410ad68b5da101920c95e406b15aed0812806e42d0b5aad568404638290571ad569b420423192c838d56b2da10120d8a415c6b558ed0 720 16 (by decide +kernel)
private theorem chk_46 : RangeCovered 38 40 allTargets 736 752 :=
  chunk_sound 38 40 allTargets 1 0 736 16 (by decide +kernel)
private theorem chk_47 : RangeCovered 38 40 allTargets 752 768 :=
  chunk_sound 38 40 allTargets 1 0 752 16 (by decide +kernel)
private theorem chk_48 : RangeCovered 38 40 allTargets 768 784 :=
  chunk_sound 38 40 allTargets 19 0x21c32cba19084e6e760d05484da241d24e7370985086c4af2032735b84c15214786903945cec1e0321942bc80ce4e760d01241cda08567173b0681286e042d0b39b99834046823905719cdcac1a024311c82b8ce6e360d0210c99641c66e70f0680caf308642139b9d824156897213409cdc7c120b2bcc190a04dce3e090995e60850c26e39f0480ceb308642139b9d814158697213409cdcbc0a0b3acc190a04dce5e05099d660850c26e5af02 768 16 (by decide +kernel)
private theorem chk_49 : RangeCovered 38 40 allTargets 784 800 :=
  chunk_sound 38 40 allTargets 11 0x20ba128b4841c9ad56330a1098d641c64d6af1882a4c630f20926ad78c4125741906839cd8ac5a113421c82b8ce6c5e25058d485e24126c5af1280ceb128642139b5b884158679213409cdabc420b3ac4990a04dad5e21099d624850c26d5af10 784 16 (by decide +kernel)
private theorem chk_50 : RangeCovered 38 40 allTargets 800 816 :=
  chunk_sound 38 40 allTargets 11 0x20b9228b4841c9ad36530a0918d641c64d69f2882ac4630f209269cf944127541906839cd86c9a114321c82b8ce6c3e490594c85e24126c39f2480caf128642139b5b904156879213409cda7c820b2bc4990a04dad3e410995e24850c26d39f20 800 16 (by decide +kernel)
private theorem chk_51 : RangeCovered 38 40 allTargets 816 832 :=
  chunk_sound 38 40 allTargets 12 0x4386579432109cdadcc20b90aa34841c9ad1e71049d45241a0e7361734824ae2920d0739b1399415217468903945adcc602481bb410ace4d6e610190e095e406716b730812860e42d0b39b59984046832905719cda9cc2024319482b8ce6d2e610210d89641c66d68f30 816 16 (by decide +kernel)
private theorem chk_52 : RangeCovered 38 40 allTargets 832 848 :=
  chunk_sound 38 40 allTargets 10 0x105c8515a420e2e70f4682e482ad21071738ba2c282436590718b9c7d120ab109c3c8245c73e8905d0855a420e2e72743850846cb20e317397a14152613879048b96bd0a1421932c838c5ce6e83054858e1e4122e6b741 832 16 (by decide +kernel)
private theorem chk_53 : RangeCovered 38 40 allTargets 848 864 :=
  chunk_sound 38 40 allTargets 1 0 848 16 (by decide +kernel)
private theorem chk_54 : RangeCovered 38 40 allTargets 864 880 :=
  chunk_sound 38 40 allTargets 1 0 864 16 (by decide +kernel)
private theorem chk_55 : RangeCovered 38 40 allTargets 880 896 :=
  chunk_sound 38 40 allTargets 1 0 880 16 (by decide +kernel)
private theorem chk_56 : RangeCovered 38 40 allTargets 896 912 :=
  chunk_sound 38 40 allTargets 1 0 896 16 (by decide +kernel)
private theorem chk_57 : RangeCovered 38 40 allTargets 912 928 :=
  chunk_sound 38 40 allTargets 1 0 912 16 (by decide +kernel)
private theorem chk_58 : RangeCovered 38 40 allTargets 928 944 :=
  chunk_sound 38 40 allTargets 1 0 928 16 (by decide +kernel)
private theorem chk_59 : RangeCovered 38 40 allTargets 944 960 :=
  chunk_sound 38 40 allTargets 1 0 944 16 (by decide +kernel)
private theorem chk_60 : RangeCovered 38 40 allTargets 960 976 :=
  chunk_sound 38 40 allTargets 1 0 960 16 (by decide +kernel)
private theorem chk_61 : RangeCovered 38 40 allTargets 976 992 :=
  chunk_sound 38 40 allTargets 1 0 976 16 (by decide +kernel)
private theorem chk_62 : RangeCovered 38 40 allTargets 992 1008 :=
  chunk_sound 38 40 allTargets 1 0 992 16 (by decide +kernel)
private theorem chk_63 : RangeCovered 38 40 allTargets 1008 1024 :=
  chunk_sound 38 40 allTargets 1 0 1008 16 (by decide +kernel)

private theorem cert_ok : RangeCovered 38 40 allTargets 0 1024 := (merge_range (merge_range (merge_range (merge_range (merge_range (merge_range chk_0 chk_1) (merge_range chk_2 chk_3)) (merge_range (merge_range chk_4 chk_5) (merge_range chk_6 chk_7))) (merge_range (merge_range (merge_range chk_8 chk_9) (merge_range chk_10 chk_11)) (merge_range (merge_range chk_12 chk_13) (merge_range chk_14 chk_15)))) (merge_range (merge_range (merge_range (merge_range chk_16 chk_17) (merge_range chk_18 chk_19)) (merge_range (merge_range chk_20 chk_21) (merge_range chk_22 chk_23))) (merge_range (merge_range (merge_range chk_24 chk_25) (merge_range chk_26 chk_27)) (merge_range (merge_range chk_28 chk_29) (merge_range chk_30 chk_31))))) (merge_range (merge_range (merge_range (merge_range (merge_range chk_32 chk_33) (merge_range chk_34 chk_35)) (merge_range (merge_range chk_36 chk_37) (merge_range chk_38 chk_39))) (merge_range (merge_range (merge_range chk_40 chk_41) (merge_range chk_42 chk_43)) (merge_range (merge_range chk_44 chk_45) (merge_range chk_46 chk_47)))) (merge_range (merge_range (merge_range (merge_range chk_48 chk_49) (merge_range chk_50 chk_51)) (merge_range (merge_range chk_52 chk_53) (merge_range chk_54 chk_55))) (merge_range (merge_range (merge_range chk_56 chk_57) (merge_range chk_58 chk_59)) (merge_range (merge_range chk_60 chk_61) (merge_range chk_62 chk_63))))))

private lemma sel4_eq (m : Fin 4 → Nat) (k : Fin 4) :
    sel4 (m 0) (m 1) (m 2) (m 3) k.val = m k := by
  fin_cases k <;> rfl

private lemma rowDeg10_eq_degree (Q : SimpleGraph (Fin 10)) [DecidableRel Q.Adj]
    {g : Fin 10 → Fin 10 → Bool} (hg : ∀ i j, g i j = decide (Q.Adj i j)) (i : Fin 10) :
    rowDeg10 g i = Q.degree i := by
  rw [← Q.card_neighborFinset_eq_degree]
  have hsub : Q.neighborFinset i = Finset.univ.filter (fun j : Fin 10 => g i j = true) := by
    ext j
    simp [SimpleGraph.mem_neighborFinset, hg]
  rw [hsub, Finset.card_filter, show (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} by decide]
  simp [-Finset.sum_boole, Finset.sum_insert, rowDeg10]
  omega

private lemma isoCheck_sound {Q : SimpleGraph (Fin 10)} [DecidableRel Q.Adj]
    {g : Fin 10 → Fin 10 → Bool} (hg : ∀ i j, g i j = decide (Q.Adj i j))
    {targets : List Nat} {w : Nat} (hok : isoCheck g targets w = true) :
    ∃ tgt ∈ targets, ∃ p : Equiv.Perm (Fin 10),
      ∀ i j : Fin 10, (Q.comap p).Adj i j ↔ tgt.testBit (10 * i.val + j.val) = true := by
  unfold isoCheck at hok
  split at hok
  · contradiction
  · rename_i tgt hget
    obtain ⟨hdist, hchk⟩ := Bool.and_eq_true_iff.mp hok
    let d (i : Fin 10) : Fin 10 := digit10 w i.val
    let p : Equiv.Perm (Fin 10) := Equiv.ofBijective d ⟨inj10 hdist, Finite.surjective_of_injective (inj10 hdist)⟩
    refine ⟨tgt, List.mem_of_getElem? hget, p.symm, ?_⟩
    intro i j
    have ht := takeI (takeI hchk (p.symm i)) (p.symm j)
    have hp : d (p.symm i) = i := p.apply_symm_apply i
    have hq : d (p.symm j) = j := p.apply_symm_apply j
    change decide (g (p.symm i) (p.symm j) = tgt.testBit (10 * (d (p.symm i)).val + (d (p.symm j)).val)) = true at ht
    have heq := (hg (p.symm i) (p.symm j)).symm.trans (of_decide_eq_true ht)
    rw [hp, hq] at heq
    exact ⟨fun hadj => ((decide_eq_true hadj).symm.trans heq).symm, fun htb => of_decide_eq_true (heq.trans htb)⟩

private lemma classify_Q (Q : SimpleGraph (Fin 10)) [DecidableRel Q.Adj]
    (hTri : Q.CliqueFree 3) (hInd5 : Qᶜ.CliqueFree 5)
    (hDeg : ∀ i : Fin 10, 3 ≤ Q.degree i ∧ Q.degree i ≤ 4)
    (hSum : 38 ≤ (∑ i : Fin 10, Q.degree i) ∧ (∑ i : Fin 10, Q.degree i) ≤ 40) :
    ∃ tgt ∈ allTargets, ∃ σ : Equiv.Perm (Fin 10),
      ∀ i j : Fin 10, (Q.comap σ).Adj i j ↔ tgt.testBit (10 * i.val + j.val) = true := by
  have hex4 : ∃ v₀ : Fin 10, Q.degree v₀ = 4 := by
    by_contra! hall
    have hle : (∑ i : Fin 10, Q.degree i) ≤ ∑ _i : Fin 10, 3 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := (hDeg i).2
      have h2 := hall i
      omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    omega
  obtain ⟨v₀, hv₀⟩ := hex4
  let A := Q.neighborFinset v₀
  have hA4 : A.card = 4 := (Q.card_neighborFinset_eq_degree v₀).trans hv₀
  have hv₀A : v₀ ∉ A := Q.notMem_neighborFinset_self v₀
  let B : Finset (Fin 10) := (insert v₀ A)ᶜ
  have hB5 : B.card = 5 := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem hv₀A, Fintype.card_fin, hA4]
  let eA : Fin 4 ≃ A := Fintype.equivOfCardEq (by simp [hA4])
  let eB : Fin 5 ≃ B := Fintype.equivOfCardEq (by simp [hB5])
  let rawVec (k : Fin 4) := BitVec.ofBoolListLE (List.ofFn fun u : Fin 5 => decide (Q.Adj (eA k).1 (eB u).1))
  let rawMask (k : Fin 4) : Nat := (rawVec k).toNat
  let π₄ : Equiv.Perm (Fin 4) := Tuple.sort rawMask
  let τ : Fin 10 → Fin 10 := fun x =>
    if hx0 : x.val = 0 then v₀
    else if hx4 : x.val ≤ 4 then (eA (π₄ ⟨x.val - 1, by omega⟩)).1
    else (eB ⟨x.val - 5, by omega⟩).1
  have hinj : Function.Injective τ := by
    intro x y hxy
    by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
    · exact Fin.ext (hx0.trans hy0.symm)
    · by_cases hy4 : y.val ≤ 4
      · simp only [τ, dif_pos hx0, dif_neg hy0, dif_pos hy4] at hxy
        exact (hv₀A (hxy ▸ (eA _).2)).elim
      · simp only [τ, dif_pos hx0, dif_neg hy0, dif_neg hy4] at hxy
        exact ((Finset.mem_compl.mp (hxy ▸ (eB _).2)) (Finset.mem_insert_self _ _)).elim
    · by_cases hx4 : x.val ≤ 4
      · simp only [τ, dif_neg hx0, dif_pos hx4, dif_pos hy0] at hxy
        exact (hv₀A (hxy.symm ▸ (eA _).2)).elim
      · simp only [τ, dif_neg hx0, dif_neg hx4, dif_pos hy0] at hxy
        exact ((Finset.mem_compl.mp (hxy.symm ▸ (eB _).2)) (Finset.mem_insert_self _ _)).elim
    · by_cases hx4 : x.val ≤ 4 <;> by_cases hy4 : y.val ≤ 4
      · simp only [τ, dif_neg hx0, dif_pos hx4, dif_neg hy0, dif_pos hy4] at hxy
        have hsub := π₄.injective (eA.injective (Subtype.ext hxy))
        have hv := congrArg Fin.val hsub
        dsimp at hv
        exact Fin.ext (by omega)
      · simp only [τ, dif_neg hx0, dif_pos hx4, dif_neg hy0, dif_neg hy4] at hxy
        exact ((Finset.mem_compl.mp (eB _).2) (Finset.mem_insert_of_mem (hxy ▸ (eA _).2))).elim
      · simp only [τ, dif_neg hx0, dif_neg hx4, dif_neg hy0, dif_pos hy4] at hxy
        exact ((Finset.mem_compl.mp (eB _).2) (Finset.mem_insert_of_mem (hxy.symm ▸ (eA _).2))).elim
      · simp only [τ, dif_neg hx0, dif_neg hx4, dif_neg hy0, dif_neg hy4] at hxy
        have hsub := eB.injective (Subtype.ext hxy)
        have hv := congrArg Fin.val hsub
        dsimp at hv
        exact Fin.ext (by omega)
  let σ₀ : Equiv.Perm (Fin 10) := Equiv.ofBijective τ ⟨hinj, Finite.surjective_of_injective hinj⟩
  have hσ₀ (x : Fin 10) : σ₀ x = τ x := rfl
  let Q₁ : SimpleGraph (Fin 10) := Q.comap σ₀
  have hQ₁_tri : Q₁.CliqueFree 3 := by
    intro S ⟨hp, hc⟩
    apply hTri (S.map σ₀.toEmbedding)
    refine ⟨?_, by rw [Finset.card_map, hc]⟩
    intro x hx y hy hne
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx; obtain ⟨j, hj, rfl⟩ := hy
    exact hp hi hj (fun h => hne (congrArg σ₀ h))
  have hQ₁_ind5 : Q₁ᶜ.CliqueFree 5 := by
    intro S ⟨hp, hc⟩
    apply hInd5 (S.map σ₀.toEmbedding)
    refine ⟨?_, by rw [Finset.card_map, hc]⟩
    intro x hx y hy hne
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx; obtain ⟨j, hj, rfl⟩ := hy
    have hij : i ≠ j := fun h => hne (congrArg σ₀ h)
    have hc_ij := hp hi hj hij
    exact ⟨hne, (Q₁.compl_adj i j).mp hc_ij |>.2⟩
  have hQ₁_deg_eq (i : Fin 10) : Q₁.degree i = Q.degree (σ₀ i) := by
    let iso : Q₁ ≃g Q := ⟨σ₀, fun {_ _} => Iff.rfl⟩
    exact (iso.degree_eq i).symm
  have hQ₁_deg (i : Fin 10) : 3 ≤ Q₁.degree i ∧ Q₁.degree i ≤ 4 := by
    rw [hQ₁_deg_eq]; exact hDeg (σ₀ i)
  have hQ₁_sum : 38 ≤ (∑ i : Fin 10, Q₁.degree i) ∧ (∑ i : Fin 10, Q₁.degree i) ≤ 40 := by
    have heq : (∑ i : Fin 10, Q₁.degree i) = ∑ i : Fin 10, Q.degree i := by
      simp_rw [hQ₁_deg_eq]
      exact Equiv.sum_comp σ₀ (fun x => Q.degree x)
    rwa [heq]
  let m (k : Fin 4) : Nat := rawMask (π₄ k)
  have hm_lt (k : Fin 4) : m k < 32 := by
    simpa [m, rawMask, rawVec] using (rawVec (π₄ k)).isLt
  have hm_bit (k : Fin 4) (u : Fin 5) :
      (m k).testBit u.val = decide (Q₁.Adj ⟨1 + k.val, by omega⟩ ⟨5 + u.val, by omega⟩) := by
    change (rawVec (π₄ k)).getLsbD u.val = _
    rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
    simp only [List.getElem?_ofFn, u.isLt, ↓reduceDIte, Option.getD_some]
    have hs1 : σ₀ ⟨1 + k.val, by omega⟩ = (eA (π₄ k)).1 := by
      fin_cases k <;> simp [hσ₀, τ]
    have hs2 : σ₀ ⟨5 + u.val, by omega⟩ = (eB u).1 := by
      fin_cases u <;> simp [hσ₀, τ]
    change decide (Q.Adj (eA (π₄ k)).1 (eB u).1) = decide (Q.Adj (σ₀ ⟨1 + k.val, _⟩) (σ₀ ⟨5 + u.val, _⟩))
    rw [hs1, hs2]
  have hm01 : m 0 ≤ m 1 := Tuple.monotone_sort rawMask (by decide)
  have hm12 : m 1 ≤ m 2 := Tuple.monotone_sort rawMask (by decide)
  have hm23 : m 2 ≤ m 3 := Tuple.monotone_sort rawMask (by decide)
  let pairs5 : List (Fin 5 × Fin 5) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
  let rVec := BitVec.ofBoolListLE (pairs5.map fun p => decide (Q₁.Adj ⟨5 + p.1.val, by omega⟩ ⟨5 + p.2.val, by omega⟩))
  let r : Fin 1024 := ⟨rVec.toNat, by simpa [rVec, pairs5] using rVec.isLt⟩
  have hdec_comm (x y : Fin 10) : decide (Q₁.Adj x y) = decide (Q₁.Adj y x) := by
    by_cases h : Q₁.Adj x y
    · simp [h, h.symm]
    · have h' : ¬ Q₁.Adj y x := fun hyx => h hyx.symm
      simp [h, h']
  have hadjR5 (a b : Fin 5) :
      adjR5 r.val a.val b.val = decide (Q₁.Adj ⟨5 + a.val, by omega⟩ ⟨5 + b.val, by omega⟩) := by
    fin_cases a <;> fin_cases b
    all_goals (first
      | (simp [adjR5, SimpleGraph.irrefl]; done)
      | (dsimp only [adjR5, bitIdx5]; change rVec.getLsbD _ = _; rw [BitVec.getLsbD_ofBoolListLE]; simp [pairs5, List.getD_eq_getElem?_getD]; done)
      | (rw [hdec_comm]; dsimp only [adjR5, bitIdx5]; change rVec.getLsbD _ = _; rw [BitVec.getLsbD_ofBoolListLE]; simp [pairs5, List.getD_eq_getElem?_getD]))
  have h0_adj (j : Fin 10) : Q₁.Adj 0 j ↔ (1 ≤ j.val ∧ j.val ≤ 4) := by
    change Q.Adj (σ₀ 0) (σ₀ j) ↔ _
    have hs0 : σ₀ 0 = v₀ := by rw [hσ₀]; simp [τ]
    rw [hs0, ← Q.mem_neighborFinset]
    change σ₀ j ∈ A ↔ _
    by_cases hj0 : j.val = 0
    · have hj : j = 0 := Fin.ext hj0; subst hj; rw [hs0]; simp [hv₀A]
    · by_cases hj4 : j.val ≤ 4
      · have hsj : σ₀ j = (eA (π₄ ⟨j.val - 1, by omega⟩)).1 := by rw [hσ₀]; simp [τ, hj4]; intro h; subst h; exact (hj0 rfl).elim
        rw [hsj]; exact ⟨fun _ => ⟨by omega, hj4⟩, fun _ => (eA _).2⟩
      · have hsj : σ₀ j = (eB ⟨j.val - 5, by omega⟩).1 := by rw [hσ₀]; simp [τ, hj4]; intro h; subst h; exact (hj0 rfl).elim
        rw [hsj]
        have hnotA : (eB ⟨j.val - 5, by omega⟩).1 ∉ A := fun h =>
          (Finset.mem_compl.mp (eB _).2) (Finset.mem_insert_of_mem h)
        exact ⟨fun h => (hnotA h).elim, fun h => by omega⟩
  let g := buildAdj4 r.val (m 0) (m 1) (m 2) (m 3)
  have hbuild (i j : Fin 10) : g i j = decide (Q₁.Adj i j) := by
    dsimp only [g, buildAdj4]
    by_cases hi0 : i.val = 0
    · have hi : i = 0 := Fin.ext hi0; subst hi
      simp [h0_adj j]
    · rw [if_neg hi0]
      by_cases hj0 : j.val = 0
      · have hj : j = 0 := Fin.ext hj0; subst hj
        rw [hdec_comm i 0]
        simp [h0_adj i]
      · rw [if_neg hj0]
        by_cases hi4 : i.val ≤ 4
        · rw [if_pos hi4]
          by_cases hj4 : j.val ≤ 4
          · rw [if_pos hj4, eq_comm, decide_eq_false_iff_not]
            have ha1 : Q₁.Adj 0 i := (h0_adj i).mpr ⟨by omega, hi4⟩
            have ha2 : Q₁.Adj 0 j := (h0_adj j).mpr ⟨by omega, hj4⟩
            intro hij
            exact Q₁.isIndepSet_neighborSet_of_triangleFree hQ₁_tri 0 ha1 ha2 hij.ne hij
          · rw [if_neg hj4]
            let k : Fin 4 := ⟨i.val - 1, by omega⟩
            let u : Fin 5 := ⟨j.val - 5, by omega⟩
            have hsel : sel4 (m 0) (m 1) (m 2) (m 3) (i.val - 1) = m k := sel4_eq m k
            rw [hsel]
            have hb := hm_bit k u
            have hik : (⟨1 + k.val, by omega⟩ : Fin 10) = i := Fin.ext (by dsimp [k]; omega)
            have hju : (⟨5 + u.val, by omega⟩ : Fin 10) = j := Fin.ext (by dsimp [u]; omega)
            simpa [u, hik, hju] using hb
        · rw [if_neg hi4]
          by_cases hj4 : j.val ≤ 4
          · rw [if_pos hj4]
            let k : Fin 4 := ⟨j.val - 1, by omega⟩
            let u : Fin 5 := ⟨i.val - 5, by omega⟩
            have hsel : sel4 (m 0) (m 1) (m 2) (m 3) (j.val - 1) = m k := sel4_eq m k
            rw [hsel, hdec_comm i j]
            have hb := hm_bit k u
            have hjk : (⟨1 + k.val, by omega⟩ : Fin 10) = j := Fin.ext (by dsimp [k]; omega)
            have hiu : (⟨5 + u.val, by omega⟩ : Fin 10) = i := Fin.ext (by dsimp [u]; omega)
            simpa [u, hjk, hiu] using hb
          · rw [if_neg hj4]
            let a : Fin 5 := ⟨i.val - 5, by omega⟩
            let b : Fin 5 := ⟨j.val - 5, by omega⟩
            have hr := hadjR5 a b
            have hia : (⟨5 + a.val, by omega⟩ : Fin 10) = i := Fin.ext (by dsimp [a]; omega)
            have hjb : (⟨5 + b.val, by omega⟩ : Fin 10) = j := Fin.ext (by dsimp [b]; omega)
            simpa [a, b, hia, hjb] using hr
  have hnoTriR5 : noTriR5 r.val = true := by
    by_contra hbad
    simp only [noTriR5, allI, List.all_eq_true] at hbad
    push Not at hbad
    obtain ⟨a, _, b, _, c, _, habc⟩ := hbad
    have hab : Q₁.Adj ⟨5 + a.val, by omega⟩ ⟨5 + b.val, by omega⟩ :=
      of_decide_eq_true ((hadjR5 a b).symm.trans (by revert habc; cases adjR5 r.val a.val b.val <;> simp))
    have hac : Q₁.Adj ⟨5 + a.val, by omega⟩ ⟨5 + c.val, by omega⟩ :=
      of_decide_eq_true ((hadjR5 a c).symm.trans (by revert habc; cases adjR5 r.val a.val b.val <;> cases adjR5 r.val a.val c.val <;> simp))
    have hbc : Q₁.Adj ⟨5 + b.val, by omega⟩ ⟨5 + c.val, by omega⟩ :=
      of_decide_eq_true ((hadjR5 b c).symm.trans (by revert habc; cases adjR5 r.val a.val b.val <;> cases adjR5 r.val a.val c.val <;> cases adjR5 r.val b.val c.val <;> simp))
    exact Q₁.isIndepSet_neighborSet_of_triangleFree hQ₁_tri ⟨5 + a.val, by omega⟩ hab hac hbc.ne hbc
  have hvalidCross (k : Fin 4) : validCross5 r.val (m k) = true := by
    unfold validCross5
    apply Bool.and_eq_true_iff.mpr
    constructor
    · have hrow : rowDeg10 g ⟨1 + k.val, by omega⟩ = 1 + pop5 (m k) := by
        fin_cases k <;> simp [g, rowDeg10, buildAdj4, sel4, pop5] <;> omega
      have hdegk := hQ₁_deg ⟨1 + k.val, by omega⟩
      rw [← rowDeg10_eq_degree Q₁ hbuild] at hdegk
      have h23 : pop5 (m k) = 2 ∨ pop5 (m k) = 3 := by omega
      rcases h23 with h2 | h3
      · simp [h2]
      · simp [h3]
    · by_contra hbad
      simp only [allI, List.all_eq_true] at hbad
      push Not at hbad
      obtain ⟨u, _, v, _, huv⟩ := hbad
      have hku : Q₁.Adj ⟨1 + k.val, by omega⟩ ⟨5 + u.val, by omega⟩ :=
        of_decide_eq_true ((hm_bit k u).symm.trans (by revert huv; cases (m k).testBit u.val <;> simp))
      have hkv : Q₁.Adj ⟨1 + k.val, by omega⟩ ⟨5 + v.val, by omega⟩ :=
        of_decide_eq_true ((hm_bit k v).symm.trans (by revert huv; cases (m k).testBit u.val <;> cases (m k).testBit v.val <;> simp))
      have huv_adj : Q₁.Adj ⟨5 + u.val, by omega⟩ ⟨5 + v.val, by omega⟩ :=
        of_decide_eq_true ((hadjR5 u v).symm.trans (by revert huv; cases (m k).testBit u.val <;> cases (m k).testBit v.val <;> cases adjR5 r.val u.val v.val <;> simp))
      exact Q₁.isIndepSet_neighborSet_of_triangleFree hQ₁_tri ⟨1 + k.val, by omega⟩ hku hkv huv_adj.ne huv_adj
  have hdegSumOk : degAndSumOk 38 40 g = true := by
    have hd (i : Fin 10) : 3 ≤ rowDeg10 g i ∧ rowDeg10 g i ≤ 4 := by
      rw [rowDeg10_eq_degree Q₁ hbuild]; exact hQ₁_deg i
    have hsum_eq : rowDeg10 g 0 + rowDeg10 g 1 + rowDeg10 g 2 + rowDeg10 g 3 + rowDeg10 g 4 +
        rowDeg10 g 5 + rowDeg10 g 6 + rowDeg10 g 7 + rowDeg10 g 8 + rowDeg10 g 9 =
        ∑ i : Fin 10, Q₁.degree i := by
      rw [show (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} by decide]
      simp [Finset.sum_insert, rowDeg10_eq_degree Q₁ hbuild]
      omega
    have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3; have h4 := hd 4
    have h5 := hd 5; have h6 := hd 6; have h7 := hd 7; have h8 := hd 8; have h9 := hd 9
    unfold degAndSumOk
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, hsum_eq]
    exact decide_eq_true hQ₁_sum
  have hnoInd5 : noIndepFive10 g = true := by
    unfold noIndepFive10 allI
    rw [List.all_eq_true]; intro a _
    rw [List.all_eq_true]; intro b _
    by_cases hab : a < b
    · by_cases gab : g a b = true
      · simp [hab, gab]
      · simp only [hab, decide_true, Bool.not_true, Bool.eq_false_iff.mpr gab, Bool.false_or]
        rw [List.all_eq_true]; intro c _
        by_cases hbc : b < c
        · by_cases gac : g a c = true
          · simp [hbc, gac]
          · by_cases gbc : g b c = true
            · simp [hbc, gac, gbc]
            · simp only [hbc, decide_true, Bool.not_true, Bool.eq_false_iff.mpr gac, Bool.eq_false_iff.mpr gbc, Bool.false_or]
              rw [List.all_eq_true]; intro d _
              by_cases hcd : c < d
              · by_cases gad : g a d = true
                · simp [hcd, gad]
                · by_cases gbd : g b d = true
                  · simp [hcd, gad, gbd]
                  · by_cases gcd : g c d = true
                    · simp [hcd, gad, gbd, gcd]
                    · simp only [hcd, decide_true, Bool.not_true, Bool.eq_false_iff.mpr gad, Bool.eq_false_iff.mpr gbd, Bool.eq_false_iff.mpr gcd, Bool.false_or]
                      rw [List.all_eq_true]; intro e _
                      by_cases hde : d < e
                      · by_cases gae : g a e = true
                        · simp [hde, gae]
                        · by_cases gbe : g b e = true
                          · simp [hde, gae, gbe]
                          · by_cases gce : g c e = true
                            · simp [hde, gae, gbe, gce]
                            · by_cases gde : g d e = true
                              · simp [hde, gae, gbe, gce, gde]
                              · exfalso
                                have nab : ¬ Q₁.Adj a b := of_decide_eq_false ((hbuild a b).symm.trans (Bool.eq_false_iff.mpr gab))
                                have nac : ¬ Q₁.Adj a c := of_decide_eq_false ((hbuild a c).symm.trans (Bool.eq_false_iff.mpr gac))
                                have nad : ¬ Q₁.Adj a d := of_decide_eq_false ((hbuild a d).symm.trans (Bool.eq_false_iff.mpr gad))
                                have nae : ¬ Q₁.Adj a e := of_decide_eq_false ((hbuild a e).symm.trans (Bool.eq_false_iff.mpr gae))
                                have nbc : ¬ Q₁.Adj b c := of_decide_eq_false ((hbuild b c).symm.trans (Bool.eq_false_iff.mpr gbc))
                                have nbd : ¬ Q₁.Adj b d := of_decide_eq_false ((hbuild b d).symm.trans (Bool.eq_false_iff.mpr gbd))
                                have nbe : ¬ Q₁.Adj b e := of_decide_eq_false ((hbuild b e).symm.trans (Bool.eq_false_iff.mpr gbe))
                                have ncd : ¬ Q₁.Adj c d := of_decide_eq_false ((hbuild c d).symm.trans (Bool.eq_false_iff.mpr gcd))
                                have nce : ¬ Q₁.Adj c e := of_decide_eq_false ((hbuild c e).symm.trans (Bool.eq_false_iff.mpr gce))
                                have nde : ¬ Q₁.Adj d e := of_decide_eq_false ((hbuild d e).symm.trans (Bool.eq_false_iff.mpr gde))
                                apply hQ₁_ind5 {a, b, c, d, e}
                                refine ⟨?_, ?_⟩
                                · intro x hx y hy hxy
                                  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
                                  rw [Q₁.compl_adj]
                                  refine ⟨hxy, ?_⟩
                                  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
                                  all_goals (first | exact (hxy rfl).elim | exact nab | exact nac | exact nad | exact nae | exact nbc | exact nbd | exact nbe | exact ncd | exact nce | exact nde | (intro h; exact nab h.symm) | (intro h; exact nac h.symm) | (intro h; exact nad h.symm) | (intro h; exact nae h.symm) | (intro h; exact nbc h.symm) | (intro h; exact nbd h.symm) | (intro h; exact nbe h.symm) | (intro h; exact ncd h.symm) | (intro h; exact nce h.symm) | (intro h; exact nde h.symm))
                                · have hab_ne : a ≠ b := ne_of_lt hab
                                  have hac_ne : a ≠ c := ne_of_lt (hab.trans hbc)
                                  have had_ne : a ≠ d := ne_of_lt ((hab.trans hbc).trans hcd)
                                  have hae_ne : a ≠ e := ne_of_lt (((hab.trans hbc).trans hcd).trans hde)
                                  have hbc_ne : b ≠ c := ne_of_lt hbc
                                  have hbd_ne : b ≠ d := ne_of_lt (hbc.trans hcd)
                                  have hbe_ne : b ≠ e := ne_of_lt ((hbc.trans hcd).trans hde)
                                  have hcd_ne : c ≠ d := ne_of_lt hcd
                                  have hce_ne : c ≠ e := ne_of_lt (hcd.trans hde)
                                  have hde_ne : d ≠ e := ne_of_lt hde
                                  simp [hab_ne, hac_ne, had_ne, hae_ne, hbc_ne, hbd_ne, hbe_ne, hcd_ne, hce_ne, hde_ne]
                      · simp [hde]
              · simp [hcd]
        · simp [hbc]
    · simp [hab]
  have hnoInd4R5 : noIndep4R5 r.val = true := by
    have spec (x1 x2 x3 x4 : Fin 10) (h1 : (0 : Fin 10) < x1) (h2 : x1 < x2) (h3 : x2 < x3) (h4 : x3 < x4)
        (z1 : g 0 x1 = false) (z2 : g 0 x2 = false) (z3 : g 0 x3 = false) (z4 : g 0 x4 = false) :
        (g x1 x2 || g x1 x3 || g x1 x4 || g x2 x3 || g x2 x4 || g x3 x4) = true := by
      have t1 := takeI (takeI hnoInd5 0) x1
      simp only [h1, decide_true, Bool.not_true, z1, Bool.false_or] at t1
      have t2 := takeI t1 x2
      by_cases e12 : g x1 x2 = true
      · simp [e12]
      · simp only [h2, decide_true, Bool.not_true, z2, Bool.eq_false_iff.mpr e12, Bool.false_or] at t2
        have t3 := takeI t2 x3
        by_cases e13 : g x1 x3 = true
        · simp [e13]
        · by_cases e23 : g x2 x3 = true
          · simp [e23]
          · simp only [h3, decide_true, Bool.not_true, z3, Bool.eq_false_iff.mpr e13, Bool.eq_false_iff.mpr e23, Bool.false_or] at t3
            have t4 := takeI t3 x4
            simpa [h4, z4, Bool.eq_false_iff.mpr e12, Bool.eq_false_iff.mpr e13, Bool.eq_false_iff.mpr e23] using t4
    have c0 := spec 6 7 8 9 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    have c1 := spec 5 7 8 9 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    have c2 := spec 5 6 8 9 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    have c3 := spec 5 6 7 9 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    have c4 := spec 5 6 7 8 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    dsimp only [g, buildAdj4] at c0 c1 c2 c3 c4
    unfold noIndep4R5
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩
  obtain ⟨w, hw⟩ := cert_ok r.val (Nat.zero_le _) r.isLt hnoTriR5 hnoInd4R5 (m 0) (m 1) (m 2) (m 3)
    (hm_lt 0) (hm_lt 1) (hm_lt 2) (hm_lt 3) hm01 hm12 hm23
    (hvalidCross 0) (hvalidCross 1) (hvalidCross 2) (hvalidCross 3) hdegSumOk hnoInd5
  obtain ⟨tgt, htgt_mem, p, hp⟩ := isoCheck_sound hbuild hw
  refine ⟨tgt, htgt_mem, σ₀ * p, ?_⟩
  intro i j
  exact hp i j

private def liftPerm (σ : Equiv.Perm (Fin 10)) : Equiv.Perm (Fin 24) where
  toFun x := if h : x.val < 10 then ⟨(σ ⟨x.val, h⟩).val, by omega⟩ else x
  invFun x := if h : x.val < 10 then ⟨(σ.symm ⟨x.val, h⟩).val, by omega⟩ else x
  left_inv x := by
    by_cases h : x.val < 10
    · have hs : (σ ⟨x.val, h⟩).val < 10 := (σ ⟨x.val, h⟩).isLt
      simp only [dif_pos h, dif_pos hs]
      ext; simp
    · simp [dif_neg h]
  right_inv x := by
    by_cases h : x.val < 10
    · have hs : (σ.symm ⟨x.val, h⟩).val < 10 := (σ.symm ⟨x.val, h⟩).isLt
      simp only [dif_pos h, dif_pos hs]
      ext; simp
    · simp [dif_neg h]

private lemma liftPerm_lt (σ : Equiv.Perm (Fin 10)) {x : Fin 24} (hx : x.val < 10) :
    (liftPerm σ x).val < 10 := by
  change (if h : x.val < 10 then (⟨(σ ⟨x.val, h⟩).val, _⟩ : Fin 24) else x).val < 10
  rw [dif_pos hx]; exact (σ ⟨x.val, hx⟩).isLt

private lemma liftPerm_ge (σ : Equiv.Perm (Fin 10)) {x : Fin 24} (hx : 10 ≤ x.val) :
    liftPerm σ x = x := by
  change (if h : x.val < 10 then _ else x) = x
  exact dif_neg (by omega)

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ i j : Fin 10, G.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔
      (0x7838118b851b41d06a1a841e : Nat).testBit (10 * i.val + j.val) = true) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    False

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ i j : Fin 10, G.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔
      (0x7838158a851b81d06a1a841e : Nat).testBit (10 * i.val + j.val) = true) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    False

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ i j : Fin 10, G.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔
      (0x783c168a450b81e0741a841e : Nat).testBit (10 * i.val + j.val) = true) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    False

def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ i j : Fin 10, G.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔
      (0x78781e18661b81e06619841e : Nat).testBit (10 * i.val + j.val) = true) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  unfold OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1.H4
  intro G _ hK4 hI5 L R noTriL outR hdegL hcrossL hdegR hcrossR hs_cond
  let embL : Fin 10 ↪ Fin 24 := Fin.castLEEmb (by decide)
  have hL_map : L = Finset.univ.map embL := by
    ext x
    simp only [L, embL, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hx => ⟨⟨x.val, hx⟩, by ext; rfl⟩, fun ⟨i, hi⟩ => by rw [← hi]; exact i.isLt⟩
  let Q : SimpleGraph (Fin 10) := G.comap embL
  have hQ_tri : Q.CliqueFree 3 := by
    intro S ⟨hp, hc⟩
    apply noTriL (S.map embL)
    · intro x hx; rw [hL_map]; exact Finset.map_subset_map.mpr (Finset.subset_univ S) hx
    · refine ⟨?_, by rw [Finset.card_map, hc]⟩
      intro x hx y hy hne
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx; obtain ⟨j, hj, rfl⟩ := hy
      exact hp hi hj (fun h => hne (congrArg embL h))
  have hQ_ind5 : Qᶜ.CliqueFree 5 := by
    intro S ⟨hp, hc⟩
    apply hI5 (S.map embL)
    refine ⟨?_, by rw [Finset.card_map, hc]⟩
    intro x hx y hy hne
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx; obtain ⟨j, hj, rfl⟩ := hy
    have hij : i ≠ j := fun h => hne (congrArg embL h)
    exact ⟨hne, (Q.compl_adj i j).mp (hp hi hj hij) |>.2⟩
  have hQ_deg_eq (i : Fin 10) : Q.degree i = (L.filter (G.Adj (embL i))).card := by
    rw [← Q.card_neighborFinset_eq_degree]
    have hf : L.filter (G.Adj (embL i)) = (Q.neighborFinset i).map embL := by
      ext x
      simp only [hL_map, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨⟨j, rfl⟩, hadj⟩; exact ⟨j, hadj, rfl⟩
      · rintro ⟨j, hadj, rfl⟩; exact ⟨⟨j, rfl⟩, hadj⟩
    rw [hf, Finset.card_map]
  have hQ_deg (i : Fin 10) : 3 ≤ Q.degree i ∧ Q.degree i ≤ 4 := by
    rw [hQ_deg_eq]
    exact hdegL (embL i) (by rw [hL_map]; exact Finset.mem_map_of_mem embL (Finset.mem_univ i))
  have hQ_sum_eq : (∑ i : Fin 10, Q.degree i) = ∑ v ∈ L, (L.filter (G.Adj v)).card := by
    rw [hL_map, Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ => hQ_deg_eq i
  have hQ_sum : 38 ≤ (∑ i : Fin 10, Q.degree i) ∧ (∑ i : Fin 10, Q.degree i) ≤ 40 := by
    rw [hQ_sum_eq]
    rcases hs_cond.1 with h38 | h40 <;> omega
  obtain ⟨tgt, htgt_mem, σ, hσ⟩ := classify_Q Q hQ_tri hQ_ind5 hQ_deg hQ_sum
  let ρ := liftPerm σ
  let G' : SimpleGraph (Fin 24) := G.comap ρ
  have hG'_K4 : G'.CliqueFree 4 := by
    intro S ⟨hp, hc⟩
    apply hK4 (S.map ρ.toEmbedding)
    refine ⟨?_, by rw [Finset.card_map, hc]⟩
    intro x hx y hy hne
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact hp ha hb (fun h => hne (congrArg ρ h))
  have hG'_I5 : G'ᶜ.CliqueFree 5 := by
    intro S ⟨hp, hc⟩
    apply hI5 (S.map ρ.toEmbedding)
    refine ⟨?_, by rw [Finset.card_map, hc]⟩
    intro x hx y hy hne
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    have hab : a ≠ b := fun h => hne (congrArg ρ h)
    exact ⟨hne, (G'.compl_adj a b).mp (hp ha hb hab) |>.2⟩
  have hG'_deg (v : Fin 24) : G'.degree v = G.degree (ρ v) := by
    let iso : G' ≃g G := ⟨ρ, fun {_ _} => Iff.rfl⟩
    exact (iso.degree_eq v).symm
  have hG'_adjL (i j : Fin 10) : G'.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔
      tgt.testBit (10 * i.val + j.val) = true := by
    have hρi : ρ ⟨i.val, by omega⟩ = embL (σ i) := by
      change (if h : i.val < 10 then _ else _) = _
      rw [dif_pos i.isLt]; rfl
    have hρj : ρ ⟨j.val, by omega⟩ = embL (σ j) := by
      change (if h : j.val < 10 then _ else _) = _
      rw [dif_pos j.isLt]; rfl
    change G.Adj (ρ ⟨i.val, _⟩) (ρ ⟨j.val, _⟩) ↔ _
    rw [hρi, hρj]
    exact hσ i j
  have hG'_outR : ∀ S ⊆ R, ¬ G'ᶜ.IsNClique 4 S := by
    intro S hSR ⟨hp, hc⟩
    apply outR S hSR
    refine ⟨?_, hc⟩
    intro x hx y hy hne
    have h1 := liftPerm_ge σ (Finset.mem_filter.mp (hSR hx)).2
    have h2 := liftPerm_ge σ (Finset.mem_filter.mp (hSR hy)).2
    have hc' := (G'.compl_adj x y).mp (hp hx hy hne)
    rw [G.compl_adj]
    refine ⟨hne, fun hadj => hc'.2 ?_⟩
    change G.Adj (ρ x) (ρ y)
    rwa [h1, h2]
  have hG'_crossL : ∀ v ∈ L, 2 ≤ (R.filter (G'.Adj v)).card ∧ (R.filter (G'.Adj v)).card ≤ 8 ∧ 6 ≤ G'.degree v := by
    intro v hv
    have hvlt : v.val < 10 := (Finset.mem_filter.mp hv).2
    have hρv_mem : ρ v ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, liftPerm_lt σ hvlt⟩
    have hfilt_eq : R.filter (G'.Adj v) = R.filter (G.Adj (ρ v)) := by
      ext u
      simp only [Finset.mem_filter]
      refine and_congr_right fun hu => ?_
      have hρu := liftPerm_ge σ (Finset.mem_filter.mp hu).2
      change G.Adj (ρ v) (ρ u) ↔ G.Adj (ρ v) u
      rw [hρu]
    rw [hfilt_eq, hG'_deg v]
    exact hcrossL (ρ v) hρv_mem
  have hG'_degR : ∀ u ∈ R, 5 ≤ (R.filter (G'.Adj u)).card ∧ (R.filter (G'.Adj u)).card ≤ 8 := by
    intro u hu
    have hρu := liftPerm_ge σ (Finset.mem_filter.mp hu).2
    have hfilt_eq : R.filter (G'.Adj u) = R.filter (G.Adj u) := by
      ext w
      simp only [Finset.mem_filter]
      refine and_congr_right fun hw => ?_
      have hρw := liftPerm_ge σ (Finset.mem_filter.mp hw).2
      change G.Adj (ρ u) (ρ w) ↔ G.Adj u w
      rw [hρu, hρw]
    rw [hfilt_eq]
    exact hdegR u hu
  have hG'_crossR : ∀ u ∈ R, 2 ≤ (L.filter (G'.Adj u)).card ∧ (L.filter (G'.Adj u)).card ≤ 8 ∧
      7 ≤ G'.degree u ∧ G'.degree u ≤ 13 := by
    intro u hu
    have hρu := liftPerm_ge σ (Finset.mem_filter.mp hu).2
    have hcard_eq : (L.filter (G'.Adj u)).card = (L.filter (G.Adj u)).card := by
      have himg : (L.filter (G'.Adj u)).map ρ.toEmbedding = L.filter (G.Adj u) := by
        ext w
        simp only [L, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨v, ⟨hvlt, hadj⟩, rfl⟩
          refine ⟨liftPerm_lt σ hvlt, ?_⟩
          change G.Adj (ρ u) (ρ v) at hadj
          rwa [hρu] at hadj
        · rintro ⟨hwlt, hadj⟩
          refine ⟨ρ.symm w, ⟨?_, ?_⟩, ρ.apply_symm_apply w⟩
          · change (if h : w.val < 10 then (⟨(σ.symm ⟨w.val, h⟩).val, _⟩ : Fin 24) else w).val < 10
            rw [dif_pos hwlt]; exact (σ.symm ⟨w.val, hwlt⟩).isLt
          · change G.Adj (ρ u) (ρ (ρ.symm w))
            rw [hρu, ρ.apply_symm_apply w]; exact hadj
      rw [← himg, Finset.card_map]
    rw [hcard_eq, hG'_deg u, hρu]
    exact hcrossR u hu
  simp only [allTargets, List.mem_cons, List.not_mem_nil, or_false] at htgt_mem
  rcases htgt_mem with rfl | rfl | rfl | rfl
  · exact @h1 G' _ hG'_K4 hG'_I5 hG'_adjL hG'_outR hG'_crossL hG'_degR hG'_crossR
  · exact @h2 G' _ hG'_K4 hG'_I5 hG'_adjL hG'_outR hG'_crossL hG'_degR hG'_crossR
  · exact @h3 G' _ hG'_K4 hG'_I5 hG'_adjL hG'_outR hG'_crossL hG'_degR hG'_crossR
  · exact @h4 G' _ hG'_K4 hG'_I5 hG'_adjL hG'_outR hG'_crossL hG'_degR hG'_crossR

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1_H4_R1
